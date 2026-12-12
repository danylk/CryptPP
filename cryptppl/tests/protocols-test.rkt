#lang racket
;; Tests for protocols.rkt: the Thaler protocols' arithmetic, in plain Racket.
;; Acceptance probabilities here are computed by enumerating every challenge,
;; with no CryptPPL, BDDs or model counting, so they independently check the
;; numbers that the examples compute with #lang cryptppl.
(require rackunit cryptppl/protocols)

;; enumerate : PositiveInteger Natural (Natural ... -> Boolean) -> Number
;; The fraction of all p^k challenge vectors that accepts.
(define (enumerate p k accepts?)
  (define vectors
    (for/fold ([acc '(())]) ([_ (in-range k)])
      (for*/list ([v (in-list acc)] [r (in-range p)]) (cons r v))))
  (/ (for/sum ([v (in-list vectors)]) (if (apply accepts? v) 1 0)) (length vectors)))


;; # Field arithmetic

(test-case "power-mod and inverse-mod"
  (check-equal? (power-mod 3 4 11) 4)
  (check-equal? (power-mod 7 0 11) 1)
  (check-equal? (inverse-mod 3 11) 4)
  (check-equal? (inverse-mod 10 11) 10)
  (for ([a (in-range 1 11)])
    (check-equal? (modulo (* a (inverse-mod a 11)) 11) 1 (~a a)))
  (check-exn #rx"inverse-mod" (λ () (inverse-mod 0 11))))

(test-case "interpolate-mod"
  ;; f(x) = x² + 1 mod 11 through (0, 1), (1, 2), (2, 5); f(5) = 26 = 4
  (check-equal? (interpolate-mod '(1 2 5) 5 11) 4)
  ;; it passes through its own points
  (check-equal? (for/list ([x 3]) (interpolate-mod '(1 2 5) x 11)) '(1 2 5))
  ;; a constant polynomial is constant everywhere
  (for ([x 11]) (check-equal? (interpolate-mod '(7) x 11) 7)))

(test-case "poly-mod uses Horner's rule, coefficients lowest first"
  ;; 5 + 10r + 9r² + 3r³ at r = 2: 5 + 20 + 36 + 24 = 85
  (check-equal? (poly-mod '(5 10 9 3) 2 101) 85)
  (check-equal? (poly-mod '() 7 101) 0)
  (check-equal? (for/list ([r 3]) (poly-mod '(1 1) r 11)) '(1 2 3)))

(test-case "hypercube"
  (check-equal? (hypercube 0) '(()))
  (check-equal? (length (hypercube 3)) 8)
  (check-equal? (remove-duplicates (hypercube 3)) (hypercube 3)))


;; # Reed–Solomon fingerprinting (Thaler §2.1)

(test-case "fingerprints: the collision probability, by enumeration"
  (define (agree as bs) (λ (r) (= (poly-mod as r 101) (poly-mod bs r 101))))
  (check-equal? (enumerate 101 1 (agree '(5 10 9 3) '(5 20 9 3))) 1/101)
  (check-equal? (enumerate 101 1 (agree '(5 10 9 3) '(5 10 9 3))) 1))

(test-case "fingerprints: different vectors of length n collide w.p. ≤ (n − 1)/p"
  (for* ([as '((1 2 3) (0 0 1) (4 0 6))] [bs '((1 2 4) (3 3 3) (0 6 6))])
    (check-true (<= (enumerate 7 1 (λ (r) (= (poly-mod as r 7) (poly-mod bs r 7)))) 2/7)
                (~a (list as bs)))))


;; # Freivalds (Thaler §2.2)

(define A '((1 2) (3 4)))
(define B '((5 6) (7 8)))
(define AB '((8 0) (10 6)))   ; A·B mod 11

(define ((freivalds C) r) (freivalds-accepts? A B C r 11))

(test-case "Freivalds: the correct product is always accepted"
  (check-equal? (enumerate 11 1 (freivalds AB)) 1))

(test-case "Freivalds: wrong products are caught except at roots"
  ;; an error in column 1 survives only when r = 0
  (check-equal? (enumerate 11 1 (freivalds '((8 1) (10 6)))) 1/11)
  (check-true (freivalds-accepts? A B '((8 1) (10 6)) 0 11))
  ;; an error in column 0 is always caught
  (check-equal? (enumerate 11 1 (freivalds '((9 0) (10 6)))) 0))

(test-case "Freivalds: every single-entry error meets the bound (n − 1)/p"
  (for* ([i 2] [j 2] [delta (in-range 1 11)])
    (define C (for/list ([row AB] [r (in-naturals)])
                (for/list ([e row] [c (in-naturals)])
                  (if (and (= r i) (= c j)) (modulo (+ e delta) 11) e))))
    (check-true (<= (enumerate 11 1 (freivalds C)) 1/11) (~a (list i j delta)))))


;; # Sum-check (Thaler §4.1)

;; g(x₁, x₂, x₃) = 2x₁³ + x₁x₃ + x₂x₃ over F_11, degrees (3, 1, 1)
(define (g xs) (match xs [(list x1 x2 x3) (modulo (+ (* 2 x1 x1 x1) (* x1 x3) (* x2 x3)) 11)]))
(define degrees '(3 1 1))
(define honest (sum-check-honest g 3 11 degrees))

;; accepts : Prover Natural -> (Natural Natural Natural -> Boolean)
(define ((accepts prover claim) r1 r2 r3)
  (sum-check-accepts? g 3 11 degrees claim prover (list r1 r2 r3)))

(test-case "the true sum is 1"
  (check-equal? (sum-check-claim g 3 11) 1))

(test-case "the honest first message is s₁(X) = 8X³ + 2X + 1 at 0..3"
  (check-equal? (honest '()) '(1 0 3 3)))

(test-case "the honest prover's messages are consistent with the claim"
  ;; s₁(0) + s₁(1) is the true sum
  (define s1 (honest '()))
  (check-equal? (modulo (+ (first s1) (second s1)) 11) 1))

(test-case "completeness, by enumerating all 1331 challenges"
  (check-equal? (enumerate 11 3 (accepts honest 1)) 1))

(test-case "an honest prover cannot defend a false claim"
  (check-equal? (enumerate 11 3 (accepts honest 3)) 0))

(test-case "soundness: the cheating prover wins with probability 531/1331"
  (for ([claim '(0 3 7)])
    (define pr (enumerate 11 3 (accepts (sum-check-cheating g 3 11 degrees claim) claim)))
    (check-equal? pr 531/1331 (~a claim))
    ;; exactly 1 − Π (1 − dᵢ / p), under the union bound Σ dᵢ / p
    (check-equal? pr (- 1 (* 8/11 10/11 10/11)))
    (check-true (<= pr 5/11))))

(test-case "the cheating prover is honest when its claim is true"
  (check-equal? (enumerate 11 3 (accepts (sum-check-cheating g 3 11 degrees 1) 1)) 1))

(test-case "the verifier enforces the degree bound"
  (check-false (sum-check-accepts? g 3 11 degrees 1 (λ (pre) '(1 0)) '(0 0 0))))

(test-case "the number of degrees and challenges must match"
  (check-exn #rx"sum-check-accepts" (λ () (sum-check-accepts? g 3 11 '(3 1) 1 honest '(0 0 0))))
  (check-exn #rx"sum-check-accepts" (λ () (sum-check-accepts? g 3 11 degrees 1 honest '(0 0)))))
