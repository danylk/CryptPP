#lang cryptppl
;; Freivalds' algorithm (Thaler §2.2)
;; Run with:  racket examples/freivalds.rkt
;;
;; To check a claimed product C = A·B over F_11, pick a uniform r, set
;; x = (1, r), and accept iff C·x = A·(B·x). A wrong C is accepted with
;; probability at most (n − 1)/p.

(racket
 (require cryptppl/protocols)
 (define A '((1 2) (3 4)))
 (define B '((5 6) (7 8)))
 ;; accepts : Matrix -> (Natural -> Boolean), the check for a claimed C
 (define ((accepts C) r) (freivalds-accepts? A B C r 11)))

;; A·B mod 11 = ((8 0) (10 6)) is always accepted
(pr (lift (accepts '((8 0) (10 6))) (uniform 11)) #:expect 1 #:source "completeness")
;; a wrong entry in column 1 survives only at r = 0
(pr (lift (accepts '((8 1) (10 6))) (uniform 11))
    #:expect 1/11 #:at-most (/ (- 2 1) 11)
    #:source "Thaler §2.2.4: a wrong product passes w.p. ≤ (n − 1)/p, n = 2 (tight)")
;; a wrong entry in column 0 is always caught
(pr (lift (accepts '((9 0) (10 6))) (uniform 11)) #:expect 0 #:at-most (/ (- 2 1) 11))
