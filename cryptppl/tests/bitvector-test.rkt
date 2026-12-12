#lang racket
;; Tests for bitvector.rkt. Everything here is deterministic: no flips.
(require rackunit cryptppl/formula cryptppl/bitvector)

;; # BV

;; BV is transparent, so equal? compares bit lists
(check-equal? (BV (list #t (varF 0))) (BV (list #t (varF 0))))
(check-not-equal? (BV (list #t)) (BV (list #t #f)))


;; # P1 STEP 2 (each test-case reports and moves on while unimplemented)

(test-case "nat->bv: binary, least significant bit first; 0 has no bits"
  (check-equal? (nat->bv 0) (BV '()))
  (check-equal? (nat->bv 1) (BV '(#t)))
  (check-equal? (nat->bv 2) (BV '(#f #t)))
  (check-equal? (nat->bv 6) (BV '(#f #t #t)))
  (check-equal? (nat->bv 8) (BV '(#f #f #f #t)))
  (check-equal? (nat->bv 13) (BV '(#t #f #t #t))))

(test-case "bv-width"
  (check-equal? (bv-width (nat->bv 0)) 0)
  (check-equal? (bv-width (nat->bv 1)) 1)
  (check-equal? (bv-width (nat->bv 8)) 4)
  (check-equal? (bv-width (BV (list (varF 0) #f))) 2))

(test-case "bv-pad adds #f high bits, and never shortens"
  (check-equal? (bv-pad (nat->bv 1) 3) (BV '(#t #f #f)))
  (check-equal? (bv-pad (nat->bv 0) 2) (BV '(#f #f)))
  (check-equal? (bv-pad (nat->bv 6) 3) (nat->bv 6))
  (check-equal? (bv-pad (nat->bv 6) 2) (nat->bv 6))
  (check-equal? (bv-pad (BV (list (varF 0))) 2) (BV (list (varF 0) #f))))

(test-case "bv-trim drops #f high bits only"
  (check-equal? (bv-trim (BV '(#t #f #f))) (BV '(#t)))
  (check-equal? (bv-trim (BV '(#f #f))) (BV '()))
  (check-equal? (bv-trim (BV '())) (BV '()))
  (check-equal? (bv-trim (nat->bv 6)) (nat->bv 6))
  ;; a formula high bit is not a constant, so it stays
  (check-equal? (bv-trim (BV (list #f (varF 0)))) (BV (list #f (varF 0))))
  (check-equal? (bv-trim (BV (list (varF 0) #f))) (BV (list (varF 0)))))

(test-case "bv-truncate keeps low bits, and never lengthens"
  (check-equal? (bv-truncate (nat->bv 13) 2) (BV '(#t #f)))
  (check-equal? (bv-truncate (nat->bv 13) 0) (BV '()))
  (check-equal? (bv-truncate (nat->bv 13) 4) (nat->bv 13))
  (check-equal? (bv-truncate (nat->bv 1) 4) (nat->bv 1)))

(test-case "trim and pad round-trip"
  (for ([n (in-range 0 40)])
    (check-equal? (bv-trim (bv-pad (nat->bv n) 8)) (nat->bv n) (~a n))))

(test-case "bv-eq on constants folds to a terminal"
  (check-equal? (bv-eq (nat->bv 5) (nat->bv 5)) #t)
  (check-equal? (bv-eq (nat->bv 5) (nat->bv 4)) #f)
  (check-equal? (bv-eq (nat->bv 2) (nat->bv 6)) #f)   ; only the high bit differs
  (check-equal? (bv-eq (nat->bv 1) (nat->bv 3)) #f)   ; different widths
  (check-equal? (bv-eq (nat->bv 0) (nat->bv 0)) #t)   ; width 0
  (check-equal? (bv-eq (nat->bv 0) (BV '(#f #f))) #t) ; padding
  ;; every pair of small constants
  (for* ([a (in-range 0 10)] [b (in-range 0 10)])
    (check-equal? (bv-eq (nat->bv a) (nat->bv b)) (= a b) (~a (list a b)))))

(test-case "bv-eq with formula bits"
  (define x (varF 0))
  (define y (varF 1))
  ;; x = 1 is x; x = 0 is ¬x; x = 2 is impossible
  (check-eq? (bv-eq (BV (list x)) (nat->bv 1)) x)
  (check-equal? (bv-eq (BV (list x)) (nat->bv 0)) (notF x))
  (check-equal? (bv-eq (BV (list x)) (nat->bv 2)) #f)
  ;; a number equals itself
  (check-equal? (bv-eq (BV (list x y)) (BV (list x y))) #t))


;; ===========================================================================
;; P1a STEPS 4–6
;; ===========================================================================

(define x (varF 0))
(define y (varF 1))
(define z (varF 2))

;; # STEP 4: bv-zip

(test-case "bv-zip with mk-xor on constants"
  (check-equal? (bv-zip mk-xor (nat->bv 5) (nat->bv 3)) (nat->bv 6))
  ;; equal inputs cancel, and the #f high bits are trimmed away
  (check-equal? (bv-zip mk-xor (nat->bv 5) (nat->bv 5)) (BV '()))
  ;; different widths are padded first
  (check-equal? (bv-zip mk-xor (nat->bv 1) (nat->bv 4)) (nat->bv 5))
  (check-equal? (bv-zip mk-xor (nat->bv 0) (nat->bv 6)) (nat->bv 6)))

(test-case "bv-zip agrees with Racket's bitwise operators on 0..15"
  (for* ([a (in-range 16)] [b (in-range 16)])
    (define msg (~a (list a b)))
    (check-equal? (bv-zip mk-xor (nat->bv a) (nat->bv b)) (nat->bv (bitwise-xor a b)) msg)
    (check-equal? (bv-zip mk-and (nat->bv a) (nat->bv b)) (nat->bv (bitwise-and a b)) msg)
    (check-equal? (bv-zip mk-or  (nat->bv a) (nat->bv b)) (nat->bv (bitwise-ior a b)) msg)))

(test-case "bv-zip with formula bits"
  ;; xor with a constant 1 bit negates; with a constant 0 bit copies
  (check-equal? (bv-zip mk-xor (BV (list x)) (nat->bv 1)) (BV (list (notF x))))
  ;; the one-time pad on 2 bits: key [x, y] ⊕ message 10 = [x, ¬y]
  (check-equal? (bv-zip mk-xor (BV (list x y)) (nat->bv 2)) (BV (list x (notF y))))
  ;; a value xor itself is 0
  (check-equal? (bv-zip mk-xor (BV (list x y)) (BV (list x y))) (BV '()))
  ;; and with 0 clears, or with 0 copies
  (check-equal? (bv-zip mk-and (BV (list x y)) (nat->bv 0)) (BV '()))
  (check-equal? (bv-zip mk-or (BV (list x y)) (nat->bv 0)) (BV (list x y))))


;; # STEP 5: bv-concat AND bv-slice

(test-case "bv-concat on constants: hi · 2^w + (lo mod 2^w)"
  ;; 01 ‖ 01 = 0101, even though (nat->bv 1) has width 1
  (check-equal? (bv-concat (nat->bv 1) (nat->bv 1) 2) (nat->bv 5))
  ;; lo wider than w is truncated to its w low bits
  (check-equal? (bv-concat (nat->bv 1) (nat->bv 7) 2) (nat->bv 7))
  (check-equal? (bv-concat (nat->bv 0) (nat->bv 7) 2) (nat->bv 3))
  ;; w = 0 drops lo entirely
  (check-equal? (bv-concat (nat->bv 5) (nat->bv 3) 0) (nat->bv 5))
  ;; hi = 0 leaves lo, trimmed
  (check-equal? (bv-concat (nat->bv 0) (nat->bv 3) 4) (nat->bv 3))
  (check-equal? (bv-concat (nat->bv 0) (nat->bv 0) 3) (BV '())))

(test-case "bv-concat agrees with the arithmetic definition"
  (for* ([hi (in-range 8)] [lo (in-range 8)] [w (in-range 4)])
    (check-equal? (bv-concat (nat->bv hi) (nat->bv lo) w)
                  (nat->bv (+ (* hi (expt 2 w)) (modulo lo (expt 2 w))))
                  (~a (list hi lo w)))))

(test-case "bv-concat with formula bits keeps lo's bits at the bottom"
  (check-equal? (bv-concat (BV (list y)) (BV (list x)) 1) (BV (list x y)))
  ;; lo is padded to exactly w bits before hi starts
  (check-equal? (bv-concat (BV (list y)) (BV (list x)) 2) (BV (list x #f y)))
  ;; s ‖ s for a 2-bit s
  (check-equal? (bv-concat (BV (list x y)) (BV (list x y)) 2) (BV (list x y x y))))

(test-case "bv-slice on constants: bits lo .. hi−1"
  ;; 13 = 1101; bits 1..2 are 10 = 2
  (check-equal? (bv-slice (nat->bv 13) 1 3) (nat->bv 2))
  (check-equal? (bv-slice (nat->bv 13) 0 4) (nat->bv 13))
  ;; an empty range is 0
  (check-equal? (bv-slice (nat->bv 13) 2 2) (BV '()))
  ;; slicing past the end pads with zeros
  (check-equal? (bv-slice (nat->bv 1) 2 4) (BV '()))
  (check-equal? (bv-slice (nat->bv 13) 3 6) (nat->bv 1)))

(test-case "bv-slice agrees with the arithmetic definition"
  (for* ([n (in-range 32)] [lo (in-range 6)] [hi (in-range lo 7)])
    (check-equal? (bv-slice (nat->bv n) lo hi)
                  (nat->bv (modulo (quotient n (expt 2 lo)) (expt 2 (- hi lo))))
                  (~a (list n lo hi)))))

(test-case "bv-slice with formula bits"
  (check-equal? (bv-slice (BV (list x y z)) 1 2) (BV (list y)))
  (check-equal? (bv-slice (BV (list x y z)) 0 2) (BV (list x y)))
  ;; the result is trimmed
  (check-equal? (bv-slice (BV (list x #f)) 0 2) (BV (list x))))

(test-case "slice undoes concat"
  (define lo (BV (list x y)))
  (define hi (BV (list z)))
  (define c (bv-concat hi lo 2))
  (check-equal? (bv-slice c 0 2) lo)
  (check-equal? (bv-slice c 2 3) hi))


;; # STEP 6: bv-ite

(test-case "bv-ite with a constant condition picks a branch"
  (check-equal? (bv-ite #t (nat->bv 5) (nat->bv 3)) (nat->bv 5))
  (check-equal? (bv-ite #f (nat->bv 5) (nat->bv 3)) (nat->bv 3))
  ;; branches of different widths
  (check-equal? (bv-ite #f (nat->bv 1) (nat->bv 4)) (nat->bv 4))
  (check-equal? (bv-ite #t (nat->bv 1) (nat->bv 4)) (nat->bv 1)))

(test-case "bv-ite with a formula condition: bit i = (c ∧ tᵢ) ∨ (¬c ∧ eᵢ)"
  ;; if c then 1 else 0 is c itself
  (check-equal? (bv-ite x (nat->bv 1) (nat->bv 0)) (BV (list x)))
  ;; if c then 0 else 1 is ¬c
  (check-equal? (bv-ite x (nat->bv 0) (nat->bv 1)) (BV (list (notF x))))
  ;; if c then 2 else 1: bit 0 is ¬c, bit 1 is c
  (check-equal? (bv-ite x (nat->bv 2) (nat->bv 1)) (BV (list (notF x) x)))
  ;; bits that are 0 in both branches fold to #f and are trimmed
  (check-equal? (bv-ite x (nat->bv 0) (nat->bv 0)) (BV '()))
  ;; identical 1 bits are NOT simplified syntactically (c ∨ ¬c);
  ;; the BDD stage turns that into #t
  (check-equal? (bv-ite x (nat->bv 1) (nat->bv 1)) (BV (list (orF x (notF x))))))


;; ===========================================================================
;; P1b STEP 7: bv-lift
;; ===========================================================================
(require cryptppl/bdd)

;; always? : Formula -> Boolean
;; Whether phi is true under every assignment (its BDD is the #t terminal).
(define (always? phi) (eq? (knowledge-compilation phi) #t))

;; iff : Formula Formula -> Formula
(define (iff a b) (mk-not (mk-xor a b)))

(test-case "step 7: bv-lift on constants folds to a constant"
  (check-equal? (bv-lift + (list (nat->bv 3) (nat->bv 4))) (nat->bv 7))
  (check-equal? (bv-lift (λ (a b) (modulo (* a b) 11)) (list (nat->bv 6) (nat->bv 7))) (nat->bv 9))
  (check-equal? (bv-lift (λ () 7) '()) (nat->bv 7))
  ;; a Boolean-valued function gives a Formula
  (check-equal? (bv-lift < (list (nat->bv 3) (nat->bv 5))) #t)
  (check-equal? (bv-lift < (list (nat->bv 5) (nat->bv 3))) #f))

(test-case "step 7: bv-lift on one formula bit"
  ;; 1 − v: the result bit is "v = 0", i.e. ¬x
  (check-equal? (bv-lift (λ (v) (- 1 v)) (list (BV (list x)))) (BV (list (notF x))))
  ;; a predicate that is true only at 1 is x itself
  (check-equal? (bv-lift (λ (v) (= v 1)) (list (BV (list x)))) x)
  ;; a constant function ignores its input, and the result is trimmed
  (check-equal? (bv-lift (λ (v) 0) (list (BV (list x)))) (BV '())))

(test-case "step 7: bv-lift agrees with the bit-level operations"
  (define a (BV (list x y)))
  (define b (BV (list z (varF 3))))
  ;; identity
  (check-true (always? (bv-eq (bv-lift values (list a)) a)))
  ;; bitwise xor matches bv-zip
  (check-true (always? (bv-eq (bv-lift bitwise-xor (list a b)) (bv-zip mk-xor a b))))
  ;; a predicate matches bv-eq against a constant
  (check-true (always? (iff (bv-lift (λ (v) (= v 2)) (list a)) (bv-eq a (nat->bv 2))))))

(test-case "step 7: the same input twice stays correlated"
  (define a (BV (list x y)))
  ;; v − v is always 0, never a mix of two independent copies
  (check-true (always? (bv-eq (bv-lift (λ (u v) (abs (- u v))) (list a a)) (nat->bv 0)))))

(test-case "step 7: bv-lift rejects bad functions"
  ;; mixed Boolean and number outputs
  (check-exn exn:fail? (λ () (bv-lift (λ (v) (if (= v 0) #t 3)) (list (BV (list x))))))
  ;; outputs that are not natural numbers
  (check-exn exn:fail? (λ () (bv-lift (λ (v) (- v 1)) (list (BV (list x))))))
  (check-exn exn:fail? (λ () (bv-lift (λ (v) 1/2) (list (BV (list x))))))
  ;; arity mismatch
  (check-exn exn:fail? (λ () (bv-lift (λ (v) v) (list (BV (list x)) (BV (list y))))))
  ;; f is called on every bit pattern of the input width, so it must be total there
  (check-exn exn:fail? (λ () (bv-lift (λ (v) (if (< v 3) v (error 'boom "unreachable")))
                                      (list (BV (list x y)))))))
