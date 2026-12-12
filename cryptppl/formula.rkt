#lang racket

;; Based on Professor Steven Holtzen's course on Programming with Probabilities
;; https://sholtzen.dev/fall26-pwp/Syntax_and_semantics.html

(provide mk-not mk-and mk-or mk-xor mk-ite
         (struct-out andF)
         (struct-out orF)
         (struct-out xorF)
         (struct-out notF)
         (struct-out varF))

;; A Var is a Natural
;; Interpretation: a variable that gets assigned every time flip runs.

(struct andF (e1 e2) #:transparent)
(struct orF (e1 e2) #:transparent)
(struct xorF (e1 e2) #:transparent)
(struct varF (var) #:transparent)
(struct notF (e) #:transparent)
;; A Formula is one of:
;; - #t
;; - #f
;; - (varF Var)
;; - (notF Formula)
;; - (andF Formula Formula)
;; - (orF Formula Formula)
;; - (xorF Formula Formula)
;; Interpretation: a Boolean formula

;; # Smart constructor
;; mk-not : Formula -> Formula
(define (mk-not a)
  (match a
    [#t #f]
    [#f #t]
    [(notF e) e]
    [_ (notF a)]))

;; mk-and : Formula Formula -> Formula
(define (mk-and a b)
  (cond [(or (eq? a #f) (eq? b #f)) #f]
        [(eq? a #t) b]
        [(eq? b #t) a]
        [(eq? a b) a]
        [else (andF a b)]))

;; mk-or : Formula Formula -> Formula
(define (mk-or a b)
  (cond [(or (eq? a #t) (eq? b #t)) #t]
        [(eq? a #f) b]
        [(eq? b #f) a]
        [(eq? a b) a]
        [else (orF a b)]))

;; mk-xor : Formula Formula -> Formula
(define (mk-xor a b)
  (cond [(eq? a #f) b]
        [(eq? b #f) a]
        [(eq? a #t) (mk-not b)]
        [(eq? b #t) (mk-not a)]
        [(eq? a b) #f]
        [else (xorF a b)]))

;; mk-ite : Formula Formula Formula -> Formula
(define (mk-ite c t e)
  (mk-or (mk-and c t)
         (mk-and (mk-not c) e)))
