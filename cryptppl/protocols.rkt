#lang racket

;; The arithmetic of the Thaler protocols, in plain Racket.
;; Nothing here builds a CryptPPL program: each function works on concrete
;; field elements and concrete challenges. The examples call these functions
;; inside lift, over uniform challenges, so the randomness and the exact
;; probabilities come from #lang cryptppl, and the arithmetic from here.
;;
;; Use from #lang cryptppl:
;;   (racket (require cryptppl/protocols))
;;   (pr (lift (λ (r) (freivalds-accepts? A B C r 11)) (uniform 11)))

(provide power-mod
         inverse-mod
         interpolate-mod
         poly-mod
         hypercube
         freivalds-accepts?
         sum-check-claim
         sum-check-honest
         sum-check-cheating
         sum-check-accepts?)

;; A Prover is a ((Listof Natural) -> (Listof Natural)): given the challenges
;; so far, the next message, as the round polynomial's values at 0 .. d.


;; # Field arithmetic on concrete values

;; power-mod : Natural Natural PositiveInteger -> Natural
(define (power-mod x k p)
  (for/fold ([acc (modulo 1 p)]) ([_ (in-range k)])
    (modulo (* acc x) p)))

;; inverse-mod : Natural PositiveInteger -> Natural
;; The inverse of a nonzero a modulo a prime p (Fermat).
(define (inverse-mod a p)
  (when (zero? (modulo a p))
    (error 'inverse-mod "0 has no inverse mod ~a" p))
  (power-mod (modulo a p) (- p 2) p))

;; interpolate-mod : (Listof Natural) Natural PositiveInteger -> Natural
;; The polynomial through (0, y₀), (1, y₁), …, (d, y_d), evaluated at x mod p.
(define (interpolate-mod ys x p)
  (define d (- (length ys) 1))
  (for/fold ([total 0]) ([yi (in-list ys)] [i (in-naturals)])
    (define-values (num den)
      (for/fold ([num 1] [den 1]) ([j (in-range (+ d 1))] #:unless (= i j))
        (values (modulo (* num (- x j)) p) (modulo (* den (- i j)) p))))
    (modulo (+ total (* yi num (inverse-mod den p))) p)))

;; hypercube : Natural -> (Listof (Listof Natural))
;; Every 0/1 list of length n.
(define (hypercube n)
  (if (zero? n)
      '(())
      (for*/list ([b '(0 1)] [rest (in-list (hypercube (- n 1)))])
        (cons b rest))))


;; # Sum-check (Thaler §4.1)
;; g : (Listof Natural) -> Natural is a v-variate polynomial over F_p, given
;; as a Racket function; degrees lists its degree in each variable.

;; sum-check-claim : ((Listof Natural) -> Natural) Natural PositiveInteger -> Natural
;; The true sum of g over {0,1}^v, mod p.
(define (sum-check-claim g v p)
  (modulo (for/sum ([x (in-list (hypercube v))]) (g x)) p))

;; honest-message : g v p degrees (Listof Natural) -> (Listof Natural)
;; s_j at 0 .. d_j, where j = (length prefix) + 1 and
;; s_j(X) = Σ over x ∈ {0,1}^(v−j) of g(prefix, X, x).
(define (honest-message g v p degrees prefix)
  (define j (length prefix))
  (for/list ([X (in-range (+ (list-ref degrees j) 1))])
    (modulo (for/sum ([rest (in-list (hypercube (- v j 1)))])
              (g (append prefix (list X) rest)))
            p)))

;; sum-check-honest : g v p degrees -> Prover
(define (sum-check-honest g v p degrees)
  (λ (prefix) (honest-message g v p degrees prefix)))

;; sum-check-cheating : g v p degrees Natural -> Prover
;; A prover defending a claim. Whenever its current target is already true
;; it plays honestly. Otherwise it sends s_j = h_j + δ·Q, where h_j is the
;; honest message, Q(X) = (X − 2)(X − 3)…(X − d_j − 1), and δ makes
;; s_j(0) + s_j(1) hit the target. It escapes if r_j is a root of Q, so it
;; wins with probability 1 − Π (1 − d_j / p).
(define (sum-check-cheating g v p degrees claim)
  (λ (prefix)
    (let loop ([j 0] [target (modulo claim p)])
      (define h (honest-message g v p degrees (take prefix j)))
      (define d (list-ref degrees j))
      (define s
        (if (= (modulo (+ (first h) (second h)) p) target)
            h
            (let* ([Q (for/list ([t (in-range (+ d 1))])
                        (for/fold ([acc 1]) ([a (in-range 2 (+ d 2))])
                          (modulo (* acc (- t a)) p)))]
                   [delta (modulo (* (- target (first h) (second h))
                                     (inverse-mod (+ (first Q) (second Q)) p))
                                  p)])
              (for/list ([ht (in-list h)] [qt (in-list Q)])
                (modulo (+ ht (* delta qt)) p)))))
      (if (= j (length prefix))
          s
          (loop (+ j 1) (interpolate-mod s (list-ref prefix j) p))))))

;; sum-check-verifier : g v p degrees Natural -> Verifier
;; Round 1: s_1(0) + s_1(1) = claim. Round j > 1: s_j(0) + s_j(1) = s_{j−1}(r_{j−1}).
;; Finally s_v(r_v) = g(r_1, …, r_v), one query to g. Every s_j must have
;; exactly d_j + 1 evaluations in F_p.
(define (sum-check-verifier g v p degrees claim)
  (λ (msgs rs)
    (let loop ([j 0] [target (modulo claim p)])
      (cond
        [(= j v) (= target (modulo (g rs) p))]
        [else
         (define s (list-ref msgs j))
         (and (list? s)
              (= (length s) (+ (list-ref degrees j) 1))
              (andmap (λ (y) (and (exact-nonnegative-integer? y) (< y p))) s)
              (= (modulo (+ (first s) (second s)) p) target)
              (loop (+ j 1) (interpolate-mod s (list-ref rs j) p)))]))))

;; sum-check-accepts? : g v p degrees Natural Prover (Listof Natural) -> Boolean
;; Runs the whole protocol on the challenges rs: the prover's message in
;; round j sees only the first j challenges, then the verifier decides.
(define (sum-check-accepts? g v p degrees claim prover rs)
  (unless (= (length degrees) v)
    (error 'sum-check-accepts? "expected ~a degrees, got ~a" v degrees))
  (unless (= (length rs) v)
    (error 'sum-check-accepts? "expected ~a challenges, got ~a" v rs))
  (define msgs (for/list ([j (in-range v)]) (prover (take rs j))))
  ((sum-check-verifier g v p degrees claim) msgs rs))


;; # Polynomial evaluation and Reed–Solomon fingerprinting (Thaler §2.1)

;; poly-mod : (Listof Natural) Natural PositiveInteger -> Natural
;; Σ cᵢ · rⁱ mod p, coefficients lowest degree first (Horner's rule).
(define (poly-mod cs r p)
  (for/fold ([acc 0]) ([c (in-list (reverse cs))])
    (modulo (+ (* acc r) c) p)))


;; # Freivalds' matrix check (Thaler §2.2)

;; freivalds-accepts? : Matrix Matrix Matrix Natural PositiveInteger -> Boolean
;; With x = (1, r, r², …, r^(n−1)), accept iff C·x = A·(B·x) mod p.
;; If C ≠ A·B, this holds for at most n − 1 values of r.
(define (freivalds-accepts? A B C r p)
  (define (mat-vec M x)
    (for/list ([row (in-list M)])
      (modulo (for/sum ([a (in-list row)] [b (in-list x)]) (* a b)) p)))
  (define x (for/list ([i (in-range (length A))]) (power-mod r i p)))
  (equal? (mat-vec C x) (mat-vec A (mat-vec B x))))
