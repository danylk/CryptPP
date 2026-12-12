#lang cryptppl
;; PRG security (Boneh–Shoup §3.1.1, Attack Game 3.1, Def. 3.1)
;; Run with:  racket examples/prg.rkt
;;
;; A PRG G over (S, R) = ({0,1}², {0,1}⁴): G(s) = s ‖ s, deliberately
;; insecure. Attack Game 3.1, Experiment b: the challenger sends r ← G(s)
;; with s ←R S (b = 0), or r ←R R (b = 1); the adversary outputs b̂.
;; PRGadv[A, G] = |Pr[W0] − Pr[W1]|.

(define (G s) (concat s s 2))
(define (challenger b) (if (eq b 1) (bits 4) (G (bits 2))))

;; adversary A: b̂ = 1 iff the two halves of r are equal, which is always
;; true for G and true 1/4 of the time for a random r
(define (A r) (eq (slice r 0 2) (slice r 2 4)))
(pr (A (challenger 0)) #:name "Pr[W0]" #:expect 1)
(pr (A (challenger 1)) #:name "Pr[W1]" #:expect 1/4)
(adv (A (challenger 0)) (A (challenger 1)) #:name "PRGadv[A, G]" #:as prg-adv #:expect 3/4)

;; no adversary does better
(best-adv (challenger 0) (challenger 1) #:name "max_A PRGadv[A, G] = Δ[P0, P1]"
          #:expect prg-adv #:source "Attack Game 3.1, Def. 3.1: G(s) = s ‖ s is not a secure PRG")
