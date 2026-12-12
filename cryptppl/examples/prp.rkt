#lang cryptppl
;; Permutation vs. function (Boneh–Shoup §4.4.3, Attack Game 4.3, Thm 4.6)
;; Run with:  racket examples/prp.rkt
;;
;; X = {0,1}², N = |X| = 4. Attack Game 4.3, Experiment b: the challenger
;; picks f ←R Perms[X] (b = 0) or f ←R Funs[X, X] (b = 1) and answers the
;; queries x1, ..., xQ with yi = f(xi). PFadv[A, X] = |Pr[W0] − Pr[W1]|.
;; Thm 4.6: PFadv[A, X] ≤ Q²/2N, the core of the PRF switching lemma
;; (Thm 4.4: |BCadv[A, E] − PRFadv[A, E]| ≤ Q²/2N).

(define p (random-permutation 2))
(define f (random-function 2 2))

;; a permutation's outputs are distinct, and each is still uniform
(pr (eq (p 0) (p 1)) #:expect 0)
(pr (p 1))

;; the challenger of Experiment b, answering the queries 0, 1, 2: y3 ‖ y2 ‖ y1
(define (oracle b x) (if (eq b 1) (f x) (p x)))
(define (challenger2 b) (concat (oracle b 1) (oracle b 0) 2))
(define (challenger3 b) (concat (oracle b 2) (concat (oracle b 1) (oracle b 0) 2) 4))

;; adversaries A2 and A3 (Q = 2, 3): b̂ = 1 iff two answers collide, which a permutation never does
(define (A2 ys) (eq (slice ys 0 2) (slice ys 2 4)))
(define (A3 ys)
  (let ([y1 (slice ys 0 2)] [y2 (slice ys 2 4)] [y3 (slice ys 4 6)])
    (or (eq y1 y2) (or (eq y1 y3) (eq y2 y3)))))

(adv (A2 (challenger2 0)) (A2 (challenger2 1)) #:name "PFadv[A2, X]"
     #:expect 1/4 #:at-most (/ (* 2 2) (* 2 4)) #:source "Thm 4.6 with Q = 2: PFadv ≤ Q²/2N")
(adv (A3 (challenger3 0)) (A3 (challenger3 1)) #:name "PFadv[A3, X]" #:as pf-adv
     #:expect 5/8 #:at-most (/ (* 3 3) (* 2 4)) #:source "Thm 4.6 with Q = 3: PFadv ≤ Q²/2N")

;; looking for a collision is the best strategy for three queries
(best-adv (challenger3 0) (challenger3 1) #:name "max_A PFadv[A, X] = Δ[P0, P1]"
          #:expect pf-adv #:source "Q = 3")
