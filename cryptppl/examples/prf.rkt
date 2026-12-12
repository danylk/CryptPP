#lang cryptppl
;; PRF security (Boneh–Shoup §4.4.1, Attack Game 4.2, Def. 4.2)
;; Run with:  racket examples/prf.rkt
;;
;; A PRF F over (K, X, Y) = ({0,1}², {0,1}², {0,1}²): F(k, x) = k ⊕ x,
;; deliberately insecure. Attack Game 4.2, Experiment b: the challenger
;; uses f ← F(k, ·) with k ←R K (b = 0), or f ←R Funs[X, Y] (b = 1), and
;; answers the queries x1 = 0, x2 = 1 with y1 = f(x1), y2 = f(x2).
;; PRFadv[A, F] = |Pr[W0] − Pr[W1]|  (4.21).

(define (F k x) (xor k x))
(define f (random-function 2 2))

;; the challenger of Experiment b answers both queries: y2 ‖ y1
(define (challenger b)
  (let ([k (bits 2)])
    (if (eq b 1)
        (concat (f 1) (f 0) 2)
        (concat (F k 1) (F k 0) 2))))

;; adversary A: b̂ = 1 iff y1 ⊕ y2 = 1, always true for F(k, ·)
(define (A ys) (eq (xor (slice ys 0 2) (slice ys 2 4)) 1))
(adv (A (challenger 0)) (A (challenger 1)) #:name "PRFadv[A, F]" #:as prf-adv #:expect 3/4
     #:source "§4.4.1 (eq. 4.21, Def. 4.2): F(k, x) = k ⊕ x is not a secure PRF")

;; seeing both answers, no adversary does better
(best-adv (challenger 0) (challenger 1) #:name "max_A PRFadv[A, F] = Δ[P0, P1]"
          #:expect prf-adv)
