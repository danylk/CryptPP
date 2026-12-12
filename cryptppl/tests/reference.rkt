#lang racket
;; Shared test helper: a reference enumerator for full output distributions.
;; It does not use symbolic execution, formulas, or BDDs.
(require cryptppl/syntax)

(provide reference-dist ref-num)

;; A RefValue is one of:
;; - Boolean
;; - Natural

;; ref-num : RefValue -> Natural
;; A Boolean counts as 0 or 1.
(define (ref-num v)
  (cond [(eq? v #t) 1]
        [(eq? v #f) 0]
        [else v]))

;; reference-dist : CryptPPL -> (Hash RefValue Number)
;; The full output distribution by direct enumeration.
;; Zero-probability outcomes are left out.
;; Typing follows symbolic execution: xorE is bitwise when either side is a
;; number, and ifE returns numbers when either branch can be a number.
(define (reference-dist e)
  ;; An Outcomes is a (Listof (Pair RefValue Number))
  ;; merge : Outcomes -> Outcomes, adding up repeated values
  (define (merge os)
    (for/fold ([h (hash)] #:result (hash->list h))
              ([o os])
      (hash-update h (car o) (λ (q) (+ q (cdr o))) 0)))
  ;; bool : RefValue Symbol -> Boolean
  (define (bool v who)
    (if (boolean? v) v (error who "expected a Boolean, got ~a" v)))
  ;; outcomes : CryptPPL (Hash Symbol RefValue) -> Outcomes
  (define (outcomes e env)
    (define (both e1 e2 f)
      (merge (for*/list ([o1 (outcomes e1 env)] [o2 (outcomes e2 env)])
               (cons (f (car o1) (car o2)) (* (cdr o1) (cdr o2))))))
    (define (one e1 f)
      (merge (for/list ([o (outcomes e1 env)])
               (cons (f (car o)) (cdr o)))))
    (match e
      [#t (list (cons #t 1))]
      [#f (list (cons #f 1))]
      [(flipE p) (merge (list (cons #t p) (cons #f (- 1 p))))]
      [(natE n) (list (cons n 1))]
      [(bitsE n) (for/list ([v (in-range (expt 2 n))]) (cons v (/ 1 (expt 2 n))))]
      [(varE x) (list (cons (hash-ref env x) 1))]
      [(notE e1) (one e1 (λ (v) (not (bool v 'notE))))]
      [(andE a b) (both a b (λ (x y) (and (bool x 'andE) (bool y 'andE))))]
      [(orE a b)  (both a b (λ (x y) (or (bool x 'orE) (bool y 'orE))))]
      [(xorE a b)
       (both a b (λ (x y)
                   (if (or (number? x) (number? y))
                       (bitwise-xor (ref-num x) (ref-num y))
                       (not (eq? x y)))))]
      [(eqE a b) (both a b (λ (x y) (= (ref-num x) (ref-num y))))]
      [(concatE hi lo w)
       (both hi lo (λ (h l) (+ (* (ref-num h) (expt 2 w))
                               (modulo (ref-num l) (expt 2 w)))))]
      [(sliceE e1 lo hi)
       (one e1 (λ (v) (modulo (quotient (ref-num v) (expt 2 lo))
                              (expt 2 (- hi lo)))))]
      [(ifE c t f)
       (define ot (outcomes t env))
       (define of (outcomes f env))
       (define numeric? (ormap number? (map car (append ot of))))
       (define (conv v) (if numeric? (ref-num v) v))
       (merge (for*/list ([oc (outcomes c env)]
                          [ob (if (bool (car oc) 'ifE) ot of)])
                (cons (conv (car ob)) (* (cdr oc) (cdr ob)))))]
      [(letE x a body)
       (merge (for*/list ([o1 (outcomes a env)]
                          [o2 (outcomes body (hash-set env x (car o1)))])
                (cons (car o2) (* (cdr o1) (cdr o2)))))]))
  (for/hash ([o (outcomes e (hash))] #:unless (zero? (cdr o)))
    (values (car o) (cdr o))))
