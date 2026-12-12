#lang cryptppl
;; One-time pad (Boneh–Shoup Example 2.1, Thm 2.2, Example 2.9)
;; Run with:  racket examples/otp.rkt
;;
;; The one-time pad E = (E, D) over (K, M, C) = ({0,1}², {0,1}², {0,1}²).
;; Attack Game 2.1 (semantic security), Experiment b: the adversary sends
;; m0 = 00 and m1 = 11; the challenger picks k ←R K and sends c ←R E(k, mb);
;; the adversary outputs b̂. SSadv[A, E] = |Pr[W0] − Pr[W1]|.

(define (E k m) (xor k m))
(define (D k c) (xor k c))

;; correctness: D(k, E(k, m)) = m for all k and m (§2.1.1)
(pr (let ([k (bits 2)] [m (bits 2)]) (eq (D k (E k m)) m)) #:expect 1
    #:name "Pr[D(k, E(k, m)) = m]")

;; the challenger of Experiment b
(define (challenger b) (let ([k (bits 2)]) (E k (if (eq b 1) 3 0))))

;; adversary A: b̂ = 1 iff the low bit of c is 1
(define (A c) (eq (slice c 0 1) 1))
(adv (A (challenger 0)) (A (challenger 1)) #:name "SSadv[A, E]" #:expect 0)

;; every adversary: with Pb the distribution of c in Experiment b, the best
;; advantage of any A is Δ[P0, P1] (Thm 3.10), and here P0 = P1
(best-adv (challenger 0) (challenger 1) #:name "max_A SSadv[A, E] = Δ[P0, P1]"
          #:expect 0 #:at-most 0 #:source "Thm 2.2 and Example 2.9: SSadv[A, E] = 0 for all A")
(pr (challenger 1))

;; contrast: the identity cipher E(k, m) = m hides nothing
(define (identity-challenger b) (if (eq b 1) 3 0))
(best-adv (identity-challenger 0) (identity-challenger 1)
          #:name "max_A SSadv[A, E_identity] = Δ[P0, P1]" #:expect 1)
