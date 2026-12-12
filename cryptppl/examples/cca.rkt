#lang cryptppl
;; Chosen-ciphertext attack (Boneh–Shoup §9.2, §9.4.1, Thms 9.1 and 9.2)
;; Run with:  racket examples/cca.rkt
;;
;; Attack Game 9.2 (CCA), Experiment b: the challenger picks k ←R K;
;; encryption queries (mi0, mi1) are answered with ci ←R E(k, mib), and
;; decryption queries ĉ ∉ {c1, c2, ...} with D(k, ĉ).
;; CCAadv[A, E] = |Pr[W0] − Pr[W1]|. reject is encoded as 4, outside M.

;; # Randomized counter mode with a truly random function is malleable
;; E(m) = x ‖ (f(x) ⊕ m) with x ←R X; the key k is the random function f.
(define f (random-function 2 2))
(define (E m) (let ([x (bits 2)]) (concat x (xor (f x) m) 2)))
(define (D ct) (xor (f (slice ct 2 4)) (slice ct 0 2)))

;; A queries (0, 1) and gets c; it asks to decrypt ĉ = c ⊕ 0010, which is
;; allowed since ĉ ≠ c, gets m̂ = mb ⊕ 2, and outputs 1 iff m̂ = 3.
;; The challenger returns the adversary's view m̂ ‖ c.
(define (challenger b)
  (let ([ct (E (if (eq b 1) 1 0))]) (concat (D (xor ct 2)) ct 4)))
(define (A view) (eq (slice view 4 7) 3))
(adv (A (challenger 0)) (A (challenger 1)) #:name "CCAadv[A, E]"
     #:expect 1 #:source "§9.2.1: counter mode is not CCA-secure")


;; # Encrypt-then-MAC (§9.4.1)
;; A MAC I = (S, V) over (Km, C, T) with T = {0,1}²: S(km, c) = g(c) and
;; V(km, c, t) = accept iff g(c) = t, for g ←R Funs[C, T] (an ideal PRF,
;; Thm 6.2). E_EtM(m) = t ‖ c with c ←R E(m), t ← S(km, c), and D_EtM
;; rejects unless V(km, c, t) accepts.
(define g (random-function 4 2))
(define (S ct) (g ct))
(define (V ct tag) (eq (g ct) tag))
(define (E-etm m) (let ([ct (E m)]) (concat (S ct) ct 4)))
(define (D-etm ctt) (if (V (slice ctt 0 4) (slice ctt 4 6)) (D (slice ctt 0 4)) 4))

;; the same A, keeping the old tag: ĉ = (c ⊕ 0010, t)
(define (etm-challenger b)
  (let ([ctt (E-etm (if (eq b 1) 1 0))]) (concat (D-etm (xor ctt 2)) ctt 6)))
(define (A-etm view) (eq (slice view 6 9) 3))
(adv (A-etm (etm-challenger 0)) (A-etm (etm-challenger 1)) #:name "CCAadv[A, E_EtM]"
     #:as cca-adv #:expect 1/4)
;; the best adversary for these queries. The tag t = g(c) is uniform and
;; independent of everything else in the view (ĉ ≠ c), so Δ is computed on
;; m̂ ‖ c alone, which keeps the enumeration small.
(define (etm-view b)
  (let ([ctt (E-etm (if (eq b 1) 1 0))]) (concat (D-etm (xor ctt 2)) (slice ctt 0 4) 4)))
(best-adv (etm-view 0) (etm-view 1) #:name "max_A CCAadv[A, E_EtM] = Δ[P0, P1]"
          #:expect cca-adv #:source "for these queries")


;; # The proof of Thm 9.1, as a sequence of games (Qd = 1)
;; Game 0 is the bit-guessing version of Attack Game 9.2, and Wj is the
;; event b̂ = b in Game j. Game 1 answers every decryption query with reject.
;; Both games share b, the IV and the MAC, so they live on one probability
;; space; Z is the event that the decryption query is not rejected.

(define b (flip))
(define x0 (bits 2))
(define c0 (concat x0 (xor (f x0) (if b 1 0)) 2))
(define t0 (S c0))
(define c-hat (xor c0 2))
(define not-rejected (V c-hat t0))
(define (wins m-hat) (eq (eq m-hat 3) b))

(define game0 (wins (if not-rejected (D c-hat) 4)))
(define game1 (wins 4))

(games [game0 "bit-guessing CCA game"]
       [game1 "decryption queries answered with reject"]
       #:as cca-adv* #:expect (5/8 1/2) #:source "proof of Thm 9.1, eqs. 9.5–9.7")

;; Games 0 and 1 agree unless Z
(difference-lemma game0 game1 #:Z not-rejected #:name "|Pr[W0] − Pr[W1]|"
                  #:expect 1/8 #:source "eq. 9.6, Difference Lemma (Thm 4.7)")

;; Z means the forgery (ĉ, t) wins Attack Game 6.1, so Pr[Z] is a MAC
;; advantage; Thm 9.2 gives CIadv[B_ci, E_EtM] = MACadv[B_mac, I]
(pr not-rejected #:name "Pr[Z] = MACadv[B_mac, I]" #:as mac-adv #:expect 1/4 #:at-most 1/4
    #:source "Thm 6.2 for a random g: MACadv ≤ 1/|Y|")

;; (9.3): CCAadv ≤ CPAadv + 2Qd · CIadv, with CPAadv[B_cpa, E] = 0 here
;; (Pr[W1] = 1/2, eq. 9.7), and CCAadv = 2 · CCAadv*
(adv (A-etm (etm-challenger 0)) (A-etm (etm-challenger 1)) #:name "CCAadv[A, E_EtM]"
     #:expect (* 2 cca-adv*) #:at-most (+ 0 (* 2 1 mac-adv))
     #:source "Thm 9.1, eq. 9.3: ≤ CPAadv + 2Qd · CIadv")
