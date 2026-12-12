#lang racket

;; Based on Professor Steven Holtzen's course on Programming with Probabilities
;; https://sholtzen.dev/fall26-pwp/Syntax_and_semantics.html
;; https://sholtzen.dev/fall26-pwp/Knowledge_Compilers.html

(require "syntax.rkt"
         "formula.rkt"
         "bitvector.rkt"
         "symbolic-execution.rkt"
         "bdd.rkt")

(provide compiler
         compiler-dist
         stat-dist
         symbolic-execution
         (all-from-out "syntax.rkt")
         (all-from-out "formula.rkt")
         (all-from-out "bdd.rkt")
         (struct-out BV))

;; # Inference Result

;; formula-prob : Formula WeightTable -> Number
;; Probability that phi is true under the weights w
(define (formula-prob f w)
  (bdd-wmc (knowledge-compilation f) w))

;; compiler : CryptPPL -> Number
;; The probability that a Boolean-valued program returns #t, conditioned on
;; its observations: Pr[result ∧ observed] / Pr[observed].
(define (compiler p)
  (define-values (v w obs) (symbolic-execution p))
  (define phi (as-formula v 'compiler))
  (define p-obs (observation-prob obs w))
  (/ (formula-prob (mk-and phi obs) w) p-obs))

;; observation-prob : Formula WeightTable -> Number
;; Pr[observed]; an impossible observation is an error.
(define (observation-prob obs w)
  (define q (formula-prob obs w))
  (when (zero? q)
    (error 'compiler "the observations have probability 0"))
  q)

;; A Distribution is a (Hash (U Boolean Natural) Number)
;; Interpretation: the probability of each outcome with nonzero probability.

;; compiler-dist : CryptPPL -> Distribution
;; The full output distribution, conditioned on the observations, leaving
;; out zero-probability outcomes.
;; Boolean result: Pr[#t] and Pr[#f].
;; BV result: only the values that can actually occur are visited.
(define (compiler-dist p)
  (define-values (v w obs) (symbolic-execution p))
  (define p-obs (observation-prob obs w))
  (cond
    [(BV? v)
     (for/hash ([(n q) (in-hash (bv-dist v w obs))] #:unless (zero? q))
       (values n (/ q p-obs)))]
    [else
     (define pt (/ (formula-prob (mk-and v obs) w) p-obs))
     (for/hash ([(b q) (in-hash (hash #t pt #f (- 1 pt)))]
                #:unless (zero? q))
       (values b q))]))

;; stat-dist : Distribution Distribution -> Number
;; ½ Σ |P(v) − Q(v)| over every value either distribution gives weight to.
;; It is the best advantage of any adversary, even an unbounded one, that
;; sees one sample and must tell P from Q (Boneh–Shoup §3.11).
(define (stat-dist P Q)
  (/ (for/sum ([v (in-list (remove-duplicates (append (hash-keys P) (hash-keys Q))))])
       (abs (- (hash-ref P v 0) (hash-ref Q v 0))))
     2))

;; bv-dist : BV WeightTable Formula -> Distribution
;; Joint probabilities Pr[result = n ∧ observed] (not yet divided by
;; Pr[observed]). Compiles the observation and each output bit to a BDD once,
;; then splits on the smallest variable at the top of any of them,
;; recursively. When every BDD is a terminal, paths whose observation is #f
;; are dropped and the bits spell out one value. Memoized on the BDD list.
(define (bv-dist v w obs)
  (define memo (make-hash))
  ;; top-var : BDD -> (U Var #f)
  (define (top-var b) (and (BddNode? b) (BddNode-v b)))
  ;; go : (Listof BDD) -> Distribution; the first BDD is the observation
  (define (go bs)
    (hash-ref! memo bs
               (λ ()
                 (define vars (filter-map top-var bs))
                 (cond
                   [(null? vars)
                    (if (eq? (first bs) #f)
                        (hash)
                        (hash (for/sum ([b (in-list (rest bs))] [i (in-naturals)])
                                (if (eq? b #t) (expt 2 i) 0))
                              1))]
                   [else
                    (define x (apply min vars))
                    (define px (hash-ref w x))
                    (define (branch child)
                      (for/list ([b (in-list bs)])
                        (if (eqv? (top-var b) x) (child b) b)))
                    (merge-dists
                     (if (zero? px) (hash) (scale-dist (go (branch BddNode-h)) px))
                     (if (= px 1) (hash) (scale-dist (go (branch BddNode-l)) (- 1 px))))]))))
  (go (map knowledge-compilation (cons obs (BV-bits v)))))

;; scale-dist : Distribution Number -> Distribution
(define (scale-dist d q)
  (for/hash ([(k x) (in-hash d)]) (values k (* x q))))

;; merge-dists : Distribution Distribution -> Distribution
(define (merge-dists a b)
  (for/fold ([a a]) ([(k x) (in-hash b)])
    (hash-update a k (λ (y) (+ y x)) 0)))
