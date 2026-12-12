#lang racket

;; Based on Professor Steven Holtzen's course on Programming with Probabilities
;; https://sholtzen.dev/fall26-pwp/Syntax_and_semantics.html

(require "syntax.rkt" "formula.rkt" "bitvector.rkt")

(provide symbolic-execution
         as-formula
         as-bv)

;; A Value is one of:
;; - Formula
;; - BV

;; A WeightTable is a (Hash Var Number)
;; Interpretation: maps each variable f to the probability that f is #t.
;; The weight of ¬f is 1 minus that probability.

;; A Weighted Boolean Formula is a pair of
;; - phi, a Formula
;; - w, a WeightTable
;; Interpretation: the probability of a program evaluating to #t
;; is weighted model count of phi under w.

;; # Type checking

;; as-formula : Value Symbol -> Formula
;; Returns v; errors if v is a BV
(define (as-formula v sym)
  (if (BV? v)
      (error sym "expected a Boolean but got a number")
      v))

;; as-bv : Value -> BV
;; Returns v if it is a BV; a Boolean b becomes (BV (list b))
(define (as-bv v)
  (if (BV? v)
      v
      (BV (list v))))

;; # Symbolic execution

;; symbolic-execution : CryptPPL -> (values Value WeightTable Formula)
;; Returns a Weighted Boolean Formula given a CryptPPL program, as separate
;; values, plus the observation: the formula that every observeE condition
;; holds on the path where it ran (#t for a program without observeE).
;; If the program returns a number, the first value is a BV.
(define (symbolic-execution e)
  ;; weights : (Mutable-Hash Var Number)
  (define weights (make-hash))
  ;; path : Formula, the condition under which the current expression runs
  (define path #t)
  ;; observed : Formula, the conjunction of (path → condition) over every observeE
  (define observed #t)
  ;; fresh-var! : Number -> Var
  ;; Mutation - New flip variable
  (define (fresh-var! p)
    (let [(v (hash-count weights))]
      (hash-set! weights v p)
      v))
  ;; se-inner : CryptPPL (Hash Symbol Value) -> Value
  (define (se-inner e env)
    (match e
      [#t #t]
      [#f #f]
      [(flipE p)
       (unless (and (real? p) (exact? p) (<= 0 p 1))
         (error 'flipE "p must be an exact probability between 0 and 1, got ~a" p))
       (varF (fresh-var! p))]
      [(notE e1)
       (mk-not (as-formula (se-inner e1 env) 'notE))]
      [(andE e1 e2)
       (mk-and (as-formula (se-inner e1 env) 'andE) (as-formula (se-inner e2 env) 'andE))]
      [(orE e1 e2)
       (mk-or  (as-formula (se-inner e1 env) 'orE) (as-formula (se-inner e2 env) 'orE))]
      [(xorE e1 e2)
       (let ([v1 (se-inner e1 env)]
             [v2 (se-inner e2 env)])
         (if (or (BV? v1) (BV? v2))
             (bv-zip mk-xor (as-bv v1) (as-bv v2))
             (mk-xor v1 v2)))]
      [(varE x)
       (hash-ref env x)]
      [(letE x assgn body)
       (se-inner body (hash-set env x (se-inner assgn env)))]
      [(ifE c t e)
       (let* ([rc (as-formula (se-inner c env) 'ifE)]
              [saved path]
              ;; each branch runs under its own path condition, so an
              ;; observeE inside a branch only constrains that branch
              [rt (begin (set! path (mk-and saved rc)) (se-inner t env))]
              [re (begin (set! path (mk-and saved (mk-not rc))) (se-inner e env))])
         (set! path saved)
         (if (or (BV? rt) (BV? re))
             (bv-ite rc (as-bv rt) (as-bv re))
             (mk-ite rc rt re)))]
      [(natE n)
       (unless (exact-nonnegative-integer? n)
         (error 'natE "n must be a natural number constant, got ~a" n))
       (nat->bv n)]
      [(eqE e1 e2)
       (bv-eq (as-bv (se-inner e1 env)) (as-bv (se-inner e2 env)))]
      [(bitsE n)
       (unless (exact-nonnegative-integer? n)
         (error 'bitsE "n must be a natural number constant, got ~a" n))
       (BV (for/list ([i (in-range n)]) (varF (fresh-var! 1/2))))]
      [(concatE hi lo w)
       (unless (exact-nonnegative-integer? w)
         (error 'concatE "width must be a natural number constant, got ~a" w))
       (let* ([h (as-bv (se-inner hi env))]
              [l (as-bv (se-inner lo env))])
         (bv-concat h l w))]
      [(sliceE e lo hi)
       (unless (and (exact-nonnegative-integer? lo) (exact-nonnegative-integer? hi) (<= lo hi))
         (error 'sliceE "need constants 0 <= lo <= hi, got ~a and ~a" lo hi))
       (bv-slice (as-bv (se-inner e env)) lo hi)]
      [(liftE f es)
       (unless (procedure? f)
         (error 'liftE "expected a Racket procedure, got ~a" f))
       (unless (list? es)
         (error 'liftE "expected a list of arguments, got ~a" es))
       (unless (procedure-arity-includes? f (length es))
         (error 'liftE "the function does not accept ~a argument(s)" (length es)))
       ;; for/list evaluates the arguments left to right
       (bv-lift f (for/list ([a (in-list es)]) (as-bv (se-inner a env))))]
      [(uniformE p)
       (unless (exact-positive-integer? p)
         (error 'uniformE "p must be a positive integer constant, got ~a" p))
       (uniform-bv p)]
      [(observeE c)
       (let ([rc (as-formula (se-inner c env) 'observeE)])
         (set! observed (mk-and observed (mk-or (mk-not path) rc)))
         #t)]))

  ;; uniform-bv : PositiveInteger -> BV
  ;; Uniform over {0, ..., p-1} as a chain of p-1 flips: flip i has
  ;; probability 1/(p-i); outcome i is "flips 0..i-1 false, flip i true",
  ;; and the last outcome is "every flip false". Each has probability 1/p.
  ;; Bit j of the result is the OR of the outcomes whose index has bit j set.
  (define (uniform-bv p)
    ;; outcomes : (Listof Formula), outcome i at position i
    (define outcomes
      (let loop ([i 0] [so-far #t])
        (if (= i (- p 1))
            (list so-far)
            ;; allocate flip i before recursing, so flips are numbered in order
            (let ([f (varF (fresh-var! (/ 1 (- p i))))])
              (cons (mk-and so-far f)
                    (loop (+ i 1) (mk-and so-far (mk-not f))))))))
    (bv-trim
     (BV (for/list ([j (in-range (integer-length (- p 1)))])
           (for/fold ([acc #f])
                     ([o (in-list outcomes)] [i (in-naturals)]
                      #:when (bitwise-bit-set? i j))
             (mk-or acc o))))))


  ;; Return an immutable copy for the WeightMap (helps with testing, equal?, etc)
  (define result (se-inner e (hash)))
  (values result
          (for/hash ([(k v) (in-hash weights)]) (values k v))
          observed))
