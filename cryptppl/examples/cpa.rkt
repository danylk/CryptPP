#lang cryptppl
;; Chosen-plaintext attack (Boneh–Shoup §5.3 Example 5.1, §5.4.2 Thm 5.3)
;; Run with:  racket examples/cpa.rkt
;;
;; Attack Game 5.2 (CPA), Experiment b: the challenger picks k ←R K; the
;; adversary's i-th query is a pair (mi0, mi1), answered with ci ←R E(k, mib).
;; CPAadv[A, E] = |Pr[W0] − Pr[W1]|.

;; # Example 5.1: no deterministic cipher is CPA-secure
;; E_det(k, m) = k ⊕ m. A queries (0, 1), then (0, 0), and outputs 1 iff
;; c1 = c2, which happens exactly in Experiment 0.

(define (E-det k m) (xor k m))
(define (det-challenger b)
  (let ([k (bits 2)])
    (concat (E-det k 0) (E-det k (if (eq b 1) 1 0)) 2)))   ; c2 ‖ c1
(define (A-det cs) (eq (slice cs 0 2) (slice cs 2 4)))
(adv (A-det (det-challenger 0)) (A-det (det-challenger 1)) #:name "CPAadv[A, E_det]"
     #:expect 1 #:source "Example 5.1")


;; # Randomized counter mode (§5.4.2) with ℓ = 1
;; A PRF F over (K, X, Y) = ({0,1}², {0,1}², {0,1}²), N = |X| = 4; the toy
;; F(k, x) = k ⊕ x is insecure (examples/prf.rkt).
;; E(k, m) = (x, F(k, x) ⊕ m) with x ←R X, and D(k, (x, c)) = F(k, x) ⊕ c.

(define (F k x) (xor k x))
(define (E k m) (let ([x (bits 2)]) (concat x (xor (F k x) m) 2)))    ; x ‖ c
(define (D k ct) (xor (F k (slice ct 2 4)) (slice ct 0 2)))
(pr (let ([k (bits 2)] [m (bits 2)]) (eq (D k (E k m)) m)) #:expect 1
    #:name "Pr[D(k, E(k, m)) = m]")

;; A queries (0, 0), then (0, 1). For this F, x ⊕ c = k ⊕ m, so A outputs
;; 1 iff the two unmasked values differ.
(define (challenger b) (let ([k (bits 2)]) (concat (E k (if (eq b 1) 1 0)) (E k 0) 4)))
(define (unmask ct) (xor (slice ct 0 2) (slice ct 2 4)))
(define (A cts) (not (eq (unmask (slice cts 0 4)) (unmask (slice cts 4 8)))))
(adv (A (challenger 0)) (A (challenger 1)) #:name "CPAadv[A, E]" #:expect 1)


;; # The proof of Thm 5.3, as a sequence of games (Q = 2, ℓ = 1)
;; Game 0 is the bit-guessing version of Attack Game 5.2, and Wj is the event
;; b̂ = b in Game j. All four games share b, the IVs x1, x2 and the fresh
;; values y1, y2, so Games 2 and 3 live on one probability space, as the
;; Difference Lemma needs.

(define b (flip))
(define k (bits 2))
(define x1 (bits 2))
(define x2 (bits 2))
(define y1 (bits 2))
(define y2 (bits 2))
(define f (random-function 2 2))

;; the adversary's view given the pads v1, v2 for its two queries
(define (wins v1 v2)
  (eq (A (concat (concat x2 (xor v2 (if b 1 0)) 2) (concat x1 v1 2) 4)) b))

(define game0 (wins (F k x1) (F k x2)))
(define game1 (wins (f x1) (f x2)))
(define game2 (wins y1 (if (eq x2 x1) y1 y2)))
(define game3 (wins y1 y2))

(games [game0 "bit-guessing CPA game"]
       [game1 "PRF card: F(k, ·) replaced by f ←R Funs[X, Y]"]
       [game2 "faithful gnome: f(xi) sampled lazily"]
       [game3 "forgetful gnome: y2 always fresh"]
       #:as cpa-adv* #:expect (1 5/8 5/8 1/2)
       #:source "proof of Thm 5.3, eqs. 5.16–5.21")

;; (5.17): Pr[W1] − Pr[W0] is the advantage of the PRF adversary B that
;; plays the challenger for A with its own oracle
(adv game0 game1 #:name "PRFadv[B, F]" #:as prf-adv #:expect 3/8 #:source "eq. 5.17")

;; (5.19): Games 2 and 3 agree unless Z: x1 = x2
(difference-lemma game2 game3 #:Z (eq x1 x2) #:name "|Pr[W3] − Pr[W2]|"
                  #:expect 1/8 #:source "eq. 5.19, Difference Lemma (Thm 4.7)")
(pr (eq x1 x2) #:name "Pr[Z]" #:as pr-z
    #:at-most (/ (* 2 (- 2 1) (- (* 2 1) 1)) (* 2 4))
    #:source "proof of eq. 5.20: Q(Q − 1)/2 pairs, each (2ℓ − 1)/N")

;; (5.15): CPAadv*[A, E] ≤ Q²ℓ/N + PRFadv[B, F]; CPAadv = 2 · CPAadv*
(adv game0 game3 #:name "CPAadv*[A, E] = |Pr[W0] − 1/2|" #:expect cpa-adv*
     #:at-most (+ (/ (* 2 2 1) 4) prf-adv) #:source "Thm 5.3, eq. 5.15: ≤ Q²ℓ/N + PRFadv[B, F]")

;; With a truly random function (Game 1's cipher), only the IV collision is
;; left: CPAadv ≤ 2 · Pr[Z], while (5.14) gives 2Q²ℓ/N = 2
(define (E-f m) (let ([x (bits 2)]) (concat x (xor (f x) m) 2)))
(define (challenger-f b) (concat (E-f (if (eq b 1) 1 0)) (E-f 0) 4))
(adv (A (challenger-f 0)) (A (challenger-f 1)) #:name "CPAadv[A, E_f]" #:as cpa-adv-f
     #:expect 1/4 #:at-most (* 2 pr-z) #:source "exact: 2 · Pr[Z]; Thm 5.3, eq. 5.14, gives 2Q²ℓ/N = 2")
(best-adv (challenger-f 0) (challenger-f 1) #:name "max_A CPAadv[A, E_f] = Δ[P0, P1]"
          #:expect cpa-adv-f #:source "for these queries")
