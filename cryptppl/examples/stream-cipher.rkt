#lang cryptppl
;; Stream cipher from a PRG (Boneh–Shoup §3.2, Thm 3.1)
;; Run with:  racket examples/stream-cipher.rkt
;;
;; A PRG G over (S, R) = ({0,1}², {0,1}⁴): the toy G(s) = s ‖ s.
;; The stream cipher E = (E, D) over ({0,1}², {0,1}⁴, {0,1}⁴):
;; E(s, m) = G(s) ⊕ m and D(s, c) = G(s) ⊕ c.
;; Thm 3.1: for every SS adversary A there is a PRG adversary B with
;; SSadv[A, E] = 2 · PRGadv[B, G]  (3.2).

(define (G s) (concat s s 2))
(define (E s m) (xor (G s) m))
(define (D s c) (xor (G s) c))

;; Attack Game 2.1 with m0 = 0000, m1 = 0001
(define (challenger b) (let ([s (bits 2)]) (E s (if (eq b 1) 1 0))))

;; adversary A: b̂ = 1 iff the two halves of c differ
(define (A c) (not (eq (slice c 0 2) (slice c 2 4))))
(adv (A (challenger 0)) (A (challenger 1)) #:name "SSadv[A, E]" #:expect 1)
(best-adv (challenger 0) (challenger 1) #:name "max_A SSadv[A, E] = Δ[P0, P1]" #:expect 1)


;; # The proof of Thm 3.1, as a sequence of games
;; Game 0 is the bit-guessing version of the SS game (Attack Game 2.4), and
;; Wj is the event b̂ = b in Game j. Game 1 replaces r ← G(s) with r ←R R.

(define (game0) (let ([b (flip)] [s (bits 2)]) (eq (A (xor (G s) (if b 1 0))) b)))
(define (game1) (let ([b (flip)] [r (bits 4)]) (eq (A (xor r (if b 1 0))) b)))

(games [(game0) "bit-guessing SS game"]
       [(game1) "r ← G(s) replaced by r ←R {0,1}⁴"]
       #:as w-gap #:expect (1 1/2) #:source "proof of Thm 3.1, eqs. 3.4–3.6")

;; Attack Game 3.1 (PRG), Experiment b: r ← G(s) for b = 0, r ←R R for b = 1
(define (prg-challenger b) (if (eq b 1) (bits 4) (G (bits 2))))

;; B (Fig. 3.4): given r, pick b ←R {0,1}, give A c = r ⊕ mb, and output
;; 1 iff b̂ = b
(define (B r) (let ([b (flip)]) (eq (A (xor r (if b 1 0))) b)))
(adv (B (prg-challenger 0)) (B (prg-challenger 1)) #:name "PRGadv[B, G]" #:as prg-adv
     #:expect w-gap #:source "eq. 3.6: |Pr[W0] − Pr[W1]| = PRGadv[B, G]")

;; (3.3) SSadv*[A, E] = PRGadv[B, G], so by Thm 2.10 SSadv = 2 · PRGadv
(adv (A (challenger 0)) (A (challenger 1)) #:name "SSadv[A, E]"
     #:expect (* 2 prg-adv) #:source "Thm 3.1, eq. 3.2: SSadv[A, E] = 2 · PRGadv[B, G]")
