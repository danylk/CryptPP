#lang cryptppl
;; Sum-check protocol (Thaler §4.1)
;; Run with:  racket examples/sum-check.rkt
;;
;; The prover claims H = Σ g(x) over x ∈ {0,1}³ for g = 2x₁³ + x₁x₃ + x₂x₃
;; over F_11 (the true sum is 1). In each round it sends a univariate
;; polynomial, and the verifier answers with a uniform challenge; at the end
;; the verifier queries g once. Thaler Prop. 4.1: soundness error ≤ v·d/|F|
;; (here 3·3/11 = 9/11); the per-round argument in its proof gives the
;; sharper Σ deg_i(g) / |F| = 5/11.
;; The prover and verifier are plain Racket (cryptppl/protocols); the three
;; challenges and the probabilities are CryptPPL.

(racket
 (require cryptppl/protocols)
 (define (g xs)
   (let ([x1 (car xs)] [x2 (cadr xs)] [x3 (caddr xs)])
     (modulo (+ (* 2 x1 x1 x1) (* x1 x3) (* x2 x3)) 11)))
 (define degrees '(3 1 1))
 (define honest (sum-check-honest g 3 11 degrees))
 ;; cheating : Natural -> Prover. While its claim is false, it sends the
 ;; honest polynomial plus δ · (X − 2)…(X − d − 1), and escapes only if a
 ;; challenge hits one of those roots.
 (define (cheating claim) (sum-check-cheating g 3 11 degrees claim))
 ;; run : Prover Natural -> (Natural Natural Natural -> Boolean)
 (define ((run prover claim) r1 r2 r3)
   (sum-check-accepts? g 3 11 degrees claim prover (list r1 r2 r3))))

(pr (lift (run honest 1) (uniform 11) (uniform 11) (uniform 11))
    #:expect 1 #:source "Thaler Prop. 4.1: completeness error 0")
(pr (lift (run honest 3) (uniform 11) (uniform 11) (uniform 11))
    #:expect 0 #:source "an honest prover cannot defend a false claim")
;; 1 − (8/11)(10/11)(10/11)
(pr (lift (run (cheating 3) 3) (uniform 11) (uniform 11) (uniform 11))
    #:expect 531/1331 #:at-most (/ (+ 3 1 1) 11)
    #:source "Thaler Prop. 4.1, its per-round proof with deg_i(g) for d: ≤ Σ deg_i(g) / |F| (Prop. 4.1 states v·d/|F| = 9/11)")
