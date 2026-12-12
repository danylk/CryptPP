#lang cryptppl
;; Reed–Solomon fingerprinting (Thaler §2.1)
;; Run with:  racket examples/reed-solomon.rkt
;;
;; Alice and Bob hold vectors a = (5, 10, 9, 3) and b = (5, 20, 9, 3). Each
;; is read as a polynomial over F_101, and they compare the values at one
;; uniform point r. Different polynomials of degree < n agree at r with
;; probability at most (n − 1)/p.

(racket
 (require cryptppl/protocols)
 ;; agree : (Listof Natural) (Listof Natural) -> (Natural -> Boolean)
 (define ((agree as bs) r) (= (poly-mod as r 101) (poly-mod bs r 101))))

;; the difference is −10x, which has a single root
(pr (lift (agree '(5 10 9 3) '(5 20 9 3)) (uniform 101))
    #:expect 1/101 #:at-most (/ (- 4 1) 101)
    #:source "Thaler §2.1.3: collision ≤ (n − 1)/p, n = 4")

;; equal vectors always agree
(pr (lift (agree '(5 10 9 3) '(5 10 9 3)) (uniform 101)) #:expect 1)
