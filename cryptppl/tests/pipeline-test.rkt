#lang racket
;; End-to-end tests for pipeline.rkt: compiler and compiler-dist.
(require rackunit cryptppl/pipeline "reference.rkt")


;; # CryptPPL: ONE CONSTRUCT AT A TIME

;; constants
(check-equal? (compiler #t) 1)
(check-equal? (compiler #f) 0)
(check-equal? (compiler (andE #t (flipE 2/7))) 2/7)
(check-equal? (compiler (orE #f (flipE 2/7))) 2/7)
(check-equal? (compiler (xorE #t (flipE 2/7))) 5/7)
(check-equal? (compiler (ifE #f (flipE 1/3) (flipE 2/7))) 2/7)

;; flip
(check-equal? (compiler (flipE 2/7)) 2/7)
(check-equal? (compiler (flipE 0)) 0)
(check-equal? (compiler (flipE 1)) 1)

;; not
(check-equal? (compiler (notE (flipE 2/7))) 5/7)
(check-equal? (compiler (notE (notE (flipE 3/8)))) 3/8)

;; and: independent flips multiply
(check-equal? (compiler (andE (flipE 1/2) (andE (flipE 1/3) (flipE 1/4)))) 1/24)
(check-equal? (compiler (andE (flipE 1) (flipE 3/5))) 3/5)
(check-equal? (compiler (andE (flipE 0) (flipE 3/5))) 0)

;; or: 1 - P(all false) = 1 - 1/2 · 2/3 · 3/4
(check-equal? (compiler (orE (flipE 1/2) (orE (flipE 1/3) (flipE 1/4)))) 3/4)
(check-equal? (compiler (orE (flipE 0) (flipE 3/5))) 3/5)
(check-equal? (compiler (orE (flipE 1) (flipE 3/5))) 1)

;; xor: exactly one side is true, 1/3 · 3/4 + 2/3 · 1/4
(check-equal? (compiler (xorE (flipE 1/3) (flipE 1/4))) 5/12)
(check-equal? (compiler (xorE (flipE 0) (flipE 2/7))) 2/7)
(check-equal? (compiler (xorE (flipE 1) (flipE 2/7))) 5/7)

;; xor of a coin with itself is never true; with its negation, always
(check-equal? (compiler (letE 'x (flipE 2/5) (xorE (varE 'x) (varE 'x)))) 0)
(check-equal? (compiler (letE 'x (flipE 2/5) (xorE (varE 'x) (notE (varE 'x))))) 1)

;; Equality of two coins is ¬(a ⊕ b): 1 - 5/12
(check-equal? (compiler (notE (xorE (flipE 1/3) (flipE 1/4)))) 7/12)

;; One-time pad: a fair key bit hides any message bit
(check-equal? (compiler (letE 'm (flipE 1/7) (xorE (flipE 1/2) (varE 'm)))) 1/2)
(check-equal? (compiler (letE 'm (flipE 1) (xorE (flipE 1/2) (varE 'm)))) 1/2)

;; if: 1/3 · 1/2 + 2/3 · 1/5
(check-equal? (compiler (ifE (flipE 1/3) (flipE 1/2) (flipE 1/5))) 3/10)

;; A certain condition picks one branch
(check-equal? (compiler (ifE (flipE 1) (flipE 2/7) (flipE 5/9))) 2/7)
(check-equal? (compiler (ifE (flipE 0) (flipE 2/7) (flipE 5/9))) 5/9)

;; Identical branches make the condition irrelevant
(check-equal? (compiler (ifE (flipE 1/3) (flipE 2/5) (flipE 2/5))) 2/5)

;; The condition is one coin, not two: if it were copied,
;; this would be c1 ∨ ¬c2 = 3/4 instead of 1
(check-equal? (compiler (ifE (flipE 1/2) (flipE 1) (flipE 1))) 1)

;; The condition can be used in a branch: 1/4 + 3/4 · 1/2
(check-equal? (compiler (letE 'c (flipE 1/4)
                              (ifE (varE 'c) (varE 'c) (flipE 1/2))))
              5/8)

;; if c then c else ¬c is always true
(check-equal? (compiler (letE 'c (flipE 1/3)
                              (ifE (varE 'c) (varE 'c) (notE (varE 'c)))))
              1)

;; if a then b else #f is a ∧ b
(check-equal? (compiler (letE 'a (flipE 1/3)
                              (letE 'b (flipE 1/4)
                                    (ifE (varE 'a) (varE 'b) (flipE 0)))))
              1/12)

;; let: one shared coin vs. two separate coins
(check-equal? (compiler (letE 'x (flipE 2/5) (orE (varE 'x) (varE 'x)))) 2/5)
(check-equal? (compiler (orE (flipE 2/5) (flipE 2/5))) 16/25)

;; let can bind a compound expression, which is then shared
(check-equal? (compiler (letE 'x (orE (flipE 1/2) (flipE 1/2))
                              (andE (varE 'x) (varE 'x))))
              3/4)

;; An unused let doesn't change the result
(check-equal? (compiler (letE 'x (flipE 1/9) (flipE 2/3))) 2/3)

;; Shadowing: the inner binding wins
(check-equal? (compiler (letE 'x (flipE 1/5) (letE 'x (flipE 4/5) (varE 'x)))) 4/5)

;; An inner let refers to an outer one:
;; y = x ∧ f, so y ∨ ¬x = f ∨ ¬x, and 1 - P(x ∧ ¬f) = 1 - 1/2 · 2/3
(check-equal? (compiler (letE 'x (flipE 1/2)
                              (letE 'y (andE (varE 'x) (flipE 1/3))
                                    (orE (varE 'y) (notE (varE 'x))))))
              2/3)


;; # CryptPPL: COMBINED PROGRAMS

;; Correlation: a coin against itself
(check-equal? (compiler (letE 'x (flipE 3/7) (orE (varE 'x) (notE (varE 'x))))) 1)
(check-equal? (compiler (letE 'x (flipE 3/7) (andE (varE 'x) (notE (varE 'x))))) 0)

;; Implication a → b, written ¬a ∨ b: 1 - P(a ∧ ¬b) = 1 - 1/3 · 3/4
(check-equal? (compiler (letE 'a (flipE 1/3)
                              (letE 'b (flipE 1/4)
                                    (orE (notE (varE 'a)) (varE 'b)))))
              3/4)

;; Majority of three coins with p = 1/3: 3p2(1 - p) + p3 = 7/27
(check-equal? (compiler (letE 'a (flipE 1/3)
                              (letE 'b (flipE 1/3)
                                    (letE 'c (flipE 1/3)
                                          (orE (andE (varE 'a) (varE 'b))
                                               (orE (andE (varE 'a) (varE 'c))
                                                    (andE (varE 'b) (varE 'c))))))))
              7/27)

;; Encrypt then decrypt with the same key gives back the message:
;; (m ⊕ k) ⊕ k = m, so this is always true
(check-equal? (compiler (letE 'm (flipE 1/3)
                              (letE 'k (flipE 1/2)
                                    (letE 'c (xorE (varE 'm) (varE 'k))
                                          (notE (xorE (xorE (varE 'c) (varE 'k))
                                                      (varE 'm)))))))
              1)

;; and-chain : Natural -> CryptPPL
;; The conjunction of n separate fair coins.
(define (and-chain n)
  (if (= n 1)
      (flipE 1/2)
      (andE (flipE 1/2) (and-chain (- n 1)))))

;; Many variables: probability 1/2^40
(check-equal? (compiler (and-chain 40)) (expt 1/2 40))

;; parity : Natural -> CryptPPL
;; Whether an odd number of n coins (each with p = 1/3) come up true.
;; Each accumulator is let-bound, so the formula shares it rather than copying it.
(define (parity n)
  (define (acc i) (string->symbol (format "acc~a" i)))
  (define (build i)
    (if (= i n)
        (varE (acc (- n 1)))
        (letE (acc i) (xorE (varE (acc (- i 1))) (flipE 1/3))
              (build (+ i 1)))))
  (letE (acc 0) (flipE 1/3) (build 1)))

;; P(odd) = (1 - (1 - 2p)^n) / 2
(check-equal? (compiler (parity 8)) (/ (- 1 (expt 1/3 8)) 2))

;; Scale: 200 chained xors
(check-equal? (compiler (parity 200)) (/ (- 1 (expt 1/3 200)) 2))

;; if-chain : Natural -> CryptPPL
;; n nested ifs, each choosing between the previous result and a fresh coin.
;; The shared condition formulas make this a DAG, like parity.
(define (if-chain n)
  (define (acc i) (string->symbol (format "r~a" i)))
  (define (build i)
    (if (= i n)
        (varE (acc (- n 1)))
        (letE (acc i) (ifE (flipE 1/2) (varE (acc (- i 1))) (flipE 1/3))
              (build (+ i 1)))))
  (letE (acc 0) (flipE 1/3) (build 1)))

;; Every coin has p = 1/3 and every branch keeps a coin with p = 1/3
(check-equal? (compiler (if-chain 100)) 1/3)


;; # CryptPPL: EXHAUSTIVE AND RANDOM TESTING AGAINST A REFERENCE

;; reference : CryptPPL -> Number
;; Computes the probability of #t by enumerating outcomes directly,
;; without symbolic execution, BDDs, or model counting.
;; Unlike symbolic-execution, ifE runs only the branch that is taken.
(define (reference e)
  ;; An Outcomes is a (List (Pair #t Number) (Pair #f Number))
  (define (merge os)
    (list (cons #t (for/sum ([o os] #:when (car o)) (cdr o)))
          (cons #f (for/sum ([o os] #:unless (car o)) (cdr o)))))
  ;; outcomes : CryptPPL (Hash Symbol Boolean) -> Outcomes
  (define (outcomes e env)
    (match e
      [#t (list (cons #t 1) (cons #f 0))]
      [#f (list (cons #t 0) (cons #f 1))]
      [(flipE p) (list (cons #t p) (cons #f (- 1 p)))]
      [(notE e1)
       (merge (for/list ([o (outcomes e1 env)])
                (cons (not (car o)) (cdr o))))]
      [(andE e1 e2)
       (merge (for*/list ([o1 (outcomes e1 env)] [o2 (outcomes e2 env)])
                (cons (and (car o1) (car o2)) (* (cdr o1) (cdr o2)))))]
      [(orE e1 e2)
       (merge (for*/list ([o1 (outcomes e1 env)] [o2 (outcomes e2 env)])
                (cons (or (car o1) (car o2)) (* (cdr o1) (cdr o2)))))]
      [(xorE e1 e2)
       (merge (for*/list ([o1 (outcomes e1 env)] [o2 (outcomes e2 env)])
                (cons (not (eq? (car o1) (car o2))) (* (cdr o1) (cdr o2)))))]
      [(ifE c t f)
       (merge (for*/list ([oc (outcomes c env)]
                          [ob (outcomes (if (car oc) t f) env)])
                (cons (car ob) (* (cdr oc) (cdr ob)))))]
      [(varE x) (merge (list (cons (hash-ref env x) 1)))]
      [(letE x a body)
       (merge (for*/list ([o1 (outcomes a env)]
                          [o2 (outcomes body (hash-set env x (car o1)))])
                (cons (car o2) (* (cdr o1) (cdr o2)))))]))
  (cdr (first (outcomes e (hash)))))

;; The reference agrees with hand-computed answers
(check-equal? (reference #t) 1)
(check-equal? (reference (andE #t (flipE 2/7))) 2/7)
(check-equal? (reference (orE (flipE 2/5) (flipE 2/5))) 16/25)
(check-equal? (reference (parity 8)) (/ (- 1 (expt 1/3 8)) 2))
(check-equal? (reference (xorE (flipE 1/3) (flipE 1/4))) 5/12)
(check-equal? (reference (ifE (flipE 1/3) (flipE 1/2) (flipE 1/5))) 3/10)

(define names '(x y))

;; all-programs : Natural (Listof Symbol) (Listof (U Number Boolean)) -> (Listof CryptPPL)
;; Every program of depth at most d whose variables are all in scope.
;; Each atom is a flip probability, or a Boolean used as a constant.
;; ifE takes its three parts from the leaves only, since all combinations
;; of three smaller programs would be too many to test.
(define (all-programs d scope atoms)
  (define leaves (append (for/list ([a atoms]) (if (boolean? a) a (flipE a)))
                         (map varE (remove-duplicates scope))))
  (if (= d 0)
      leaves
      (let ([smaller (all-programs (- d 1) scope atoms)])
        (append leaves
                (map notE smaller)
                (for*/list ([a smaller] [b smaller]) (andE a b))
                (for*/list ([a smaller] [b smaller]) (orE a b))
                (for*/list ([a smaller] [b smaller]) (xorE a b))
                (for*/list ([c leaves] [t leaves] [f leaves]) (ifE c t f))
                (for*/list ([x names]
                            [a smaller]
                            [b (all-programs (- d 1) (cons x scope) atoms)])
                  (letE x a b))))))

;; Every program up to depth 2 built from two kinds of flip
(define small-programs (all-programs 2 '() '(1/3 1/2)))

;; Every program up to depth 1 that mixes a flip with constants,
;; so each simplification rule is exercised in every position
(define constant-programs (all-programs 1 '() '(1/3 #t #f)))

;; Every program matches the reference, and basic laws hold
(for ([p (append small-programs constant-programs)])
  (define msg (~a p))
  (define pr (compiler p))
  (check-equal? pr (reference p) msg)
  ;; a probability is between 0 and 1
  (check-true (<= 0 pr 1) msg)
  ;; complement
  (check-equal? (compiler (notE p)) (- 1 pr) msg)
  ;; two copies of a program are independent runs
  (check-equal? (compiler (andE p p)) (* pr pr) msg)
  ;; binding a program and using it twice is one run
  (check-equal? (compiler (letE 'shared p (andE (varE 'shared) (varE 'shared)))) pr msg)
  ;; an unused binding changes nothing
  (check-equal? (compiler (letE 'unused (flipE 1/7) p)) pr msg)
  ;; two independent runs differ with probability 2P(1 - P)
  (check-equal? (compiler (xorE p p)) (* 2 pr (- 1 pr)) msg)
  ;; one run never differs from itself
  (check-equal? (compiler (letE 'shared p (xorE (varE 'shared) (varE 'shared)))) 0 msg)
  ;; whichever branch runs, it is one run of p
  (check-equal? (compiler (ifE (flipE 1/3) p p)) pr msg)
  ;; if p then #t else #f is p
  (check-equal? (compiler (ifE p (flipE 1) (flipE 0))) pr msg))

(define random-probs '(0 1/5 1/4 1/3 1/2 2/3 3/4 1))
(define random-names '(x y z))

;; pick : (Listof X) -> X
(define (pick xs) (list-ref xs (random (length xs))))

;; random-program : Natural (Listof Symbol) -> CryptPPL
;; A random program of depth at most d whose variables are all in scope.
(define (random-program d scope)
  (define (leaf)
    (case (random 4)
      [(0) (if (pair? scope) (varE (pick scope)) (flipE (pick random-probs)))]
      [(1) (pick '(#t #f))]
      [else (flipE (pick random-probs))]))
  (define (sub) (random-program (- d 1) scope))
  (if (= d 0)
      (leaf)
      (case (random 7)
        [(0) (leaf)]
        [(1) (notE (sub))]
        [(2) (andE (sub) (sub))]
        [(3) (orE (sub) (sub))]
        [(4) (xorE (sub) (sub))]
        [(5) (ifE (sub) (sub) (sub))]
        [(6) (let ([x (pick random-names)])
               (letE x (sub) (random-program (- d 1) (cons x scope))))])))

;; Fixed seed, so failures can be reproduced
(random-seed 2026)

;; Larger random programs match the reference
(for ([_ (in-range 300)])
  (define p (random-program 6 '()))
  (check-equal? (compiler p) (reference p) (~a p)))

;; Inclusion-exclusion on random pairs: P(a ∧ b) + P(a ∨ b) = P(a) + P(b)
(for ([_ (in-range 200)])
  (define a (random-program 3 '()))
  (define b (random-program 3 '()))
  (check-equal? (+ (compiler (andE a b)) (compiler (orE a b)))
                (+ (compiler a) (compiler b))
                (~a (list a b))))


;; # P1 STEP 1: compiler REJECTS NUMBERS

(test-case "step 1: a number where a Boolean is required (permanent errors)"
  (check-exn exn:fail? (λ () (compiler (natE 3))))
  (check-exn exn:fail? (λ () (compiler (letE 'n (natE 3) (varE 'n)))))
  (check-exn exn:fail? (λ () (compiler (notE (natE 1)))))
  (check-exn exn:fail? (λ () (compiler (ifE (natE 1) #t #f)))))


;; # P1 STEP 2: eqE AND compiler-dist

(test-case "step 2: eqE on constants"
  (check-equal? (compiler (eqE (natE 0) (natE 0))) 1)
  (check-equal? (compiler (eqE (natE 6) (natE 6))) 1)
  (check-equal? (compiler (eqE (natE 2) (natE 6))) 0)
  (check-equal? (compiler (eqE (natE 1) (natE 3))) 0))

(test-case "step 2: a Boolean counts as the number 0 or 1"
  (check-equal? (compiler (eqE #t (natE 1))) 1)
  (check-equal? (compiler (eqE #f (natE 0))) 1)
  (check-equal? (compiler (eqE (flipE 1/3) (natE 1))) 1/3)
  (check-equal? (compiler (eqE (flipE 1/3) (natE 0))) 2/3)
  (check-equal? (compiler (eqE (flipE 1/3) (natE 2))) 0))

(test-case "step 2: eqE on two Booleans is iff"
  (check-equal? (compiler (eqE (flipE 1/3) (flipE 1/4))) 7/12)
  (check-equal? (compiler (letE 'x (flipE 1/3) (eqE (varE 'x) (varE 'x)))) 1))

(test-case "step 2: eqE composes with the Boolean forms"
  (check-equal? (compiler (letE 'n (natE 9) (eqE (varE 'n) (natE 9)))) 1)
  (check-equal? (compiler (andE (eqE (natE 3) (natE 3)) (flipE 2/7))) 2/7)
  (check-equal? (compiler (ifE (eqE (natE 1) (natE 2)) (flipE 1/3) (flipE 2/7))) 2/7)
  (check-equal? (compiler (notE (eqE (flipE 1/3) (natE 1)))) 2/3))

(test-case "step 2: compiler-dist on Booleans leaves out zero outcomes"
  (check-equal? (compiler-dist #t) (hash #t 1))
  (check-equal? (compiler-dist #f) (hash #f 1))
  (check-equal? (compiler-dist (flipE 1/3)) (hash #t 1/3 #f 2/3))
  (check-equal? (compiler-dist (flipE 1)) (hash #t 1))
  (check-equal? (compiler-dist (eqE (flipE 1/3) (natE 1))) (hash #t 1/3 #f 2/3)))

(test-case "step 2: compiler-dist on numbers, including width 0"
  (check-equal? (compiler-dist (natE 0)) (hash 0 1))
  (check-equal? (compiler-dist (natE 13)) (hash 13 1))
  (check-equal? (compiler-dist (letE 'n (natE 13) (varE 'n))) (hash 13 1)))


;; # P1 STEP 2: REFERENCE FOR DISTRIBUTIONS
;; reference-dist and ref-num come from reference.rkt

;; The distribution reference agrees with hand-computed answers
(check-equal? (reference-dist (natE 13)) (hash 13 1))
(check-equal? (reference-dist (flipE 1/3)) (hash #t 1/3 #f 2/3))
(check-equal? (reference-dist (eqE (flipE 1/3) (flipE 1/4))) (hash #t 7/12 #f 5/12))

;; ...and with the original reference on every Boolean program
(for ([p (append small-programs constant-programs)])
  (check-equal? (hash-ref (reference-dist p) #t 0) (reference p) (~a p)))

(test-case "step 2: compiler-dist matches the reference on every Boolean program"
  (for ([p (append small-programs constant-programs)])
    (define msg (~a p))
    (define d (compiler-dist p))
    (check-equal? d (reference-dist p) msg)
    (check-equal? (hash-ref d #t 0) (compiler p) msg)
    (check-equal? (apply + (hash-values d)) 1 msg)))

;; Operands for eqE: small Boolean programs and small constants
(define eq-operands
  (append (all-programs 1 '() '(1/3 1/2))
          (map natE '(0 1 2 3))))

(test-case "step 2: every eqE between two small operands matches the reference"
  (for* ([a eq-operands] [b eq-operands])
    (define p (eqE a b))
    (define msg (~a p))
    (check-equal? (compiler p) (hash-ref (reference-dist p) #t 0) msg)
    (check-equal? (compiler-dist p) (reference-dist p) msg)))

(test-case "step 2: a let-bound constant compared with every operand"
  (for* ([k '(0 1 2 3)] [a eq-operands])
    (define p (letE 'n (natE k) (eqE (varE 'n) a)))
    (check-equal? (compiler p) (hash-ref (reference-dist p) #t 0) (~a p))))


;; ===========================================================================
;; P1a STEPS 3–6
;; ===========================================================================

;; uniform : Natural -> (Hash Natural Number)
;; Each of 0 .. n−1 with probability 1/n.
(define (uniform n) (for/hash ([i (in-range n)]) (values i (/ 1 n))))


;; # STEP 3: bitsE

(test-case "step 3: bitsE is uniform"
  (check-equal? (compiler-dist (bitsE 0)) (hash 0 1))
  (check-equal? (compiler-dist (bitsE 1)) (uniform 2))
  (check-equal? (compiler-dist (bitsE 3)) (uniform 8))
  (check-equal? (compiler (eqE (bitsE 4) (natE 9))) 1/16)
  (check-equal? (compiler (eqE (bitsE 4) (natE 16))) 0))

(test-case "step 3: independent strings collide with probability 1/2^n"
  (check-equal? (compiler (eqE (bitsE 2) (bitsE 2))) 1/4)
  (check-equal? (compiler (eqE (bitsE 8) (bitsE 8))) 1/256)
  (check-equal? (compiler (letE 'k (bitsE 4) (eqE (varE 'k) (varE 'k)))) 1))


;; # STEP 4: xorE ON NUMBERS

(test-case "step 4: one-time pad: key ⊕ message is uniform for every message"
  (for ([m (in-range 16)])
    (check-equal? (compiler-dist (xorE (bitsE 4) (natE m))) (uniform 16) (~a m))))

(test-case "step 4: decryption: (m ⊕ k) ⊕ k = m"
  (check-equal? (compiler-dist (letE 'k (bitsE 3)
                                     (xorE (xorE (natE 5) (varE 'k)) (varE 'k))))
                (hash 5 1)))

(test-case "step 4: two-time pad: c1 ⊕ c2 = m1 ⊕ m2"
  (check-equal? (compiler (letE 'k (bitsE 3)
                                (eqE (xorE (xorE (natE 5) (varE 'k))
                                           (xorE (natE 2) (varE 'k)))
                                     (xorE (natE 5) (natE 2)))))
                1))

(test-case "step 4: xor with uniform stays uniform, even against a biased bit"
  (check-equal? (compiler-dist (xorE (bitsE 2) (bitsE 2))) (uniform 4))
  (check-equal? (compiler-dist (xorE (bitsE 2) (flipE 1/3))) (uniform 4)))

(test-case "step 4: xor of two biased bits as numbers"
  ;; 1 iff exactly one is true: 1/3 · 3/4 + 2/3 · 1/4 = 5/12
  (check-equal? (compiler-dist (xorE (natE 0) (xorE (flipE 1/3) (flipE 1/4))))
                (hash 1 5/12 0 7/12)))


;; # STEP 5: concatE AND sliceE

;; halves-differ : CryptPPL -> CryptPPL
;; Whether the 2-bit halves of a 4-bit value differ.
(define (halves-differ c)
  (notE (eqE (sliceE c 0 2) (sliceE c 2 4))))

(test-case "step 5: toy PRG G(s) = s ‖ s"
  (define (G s) (concatE s s 2))
  ;; the halves of G(s) always match; for a random string, 1/4 of the time
  (check-equal? (compiler (letE 's (bitsE 2) (notE (halves-differ (G (varE 's)))))) 1)
  (check-equal? (compiler (letE 'r (bitsE 4) (notE (halves-differ (varE 'r))))) 1/4)
  ;; G(s) takes only 4 of the 16 possible values
  (check-equal? (compiler-dist (letE 's (bitsE 2) (G (varE 's))))
                (hash 0 1/4 5 1/4 10 1/4 15 1/4)))

(test-case "step 5: concat and slice of random strings"
  (check-equal? (compiler-dist (concatE (bitsE 1) (bitsE 2) 2)) (uniform 8))
  (check-equal? (compiler-dist (sliceE (bitsE 4) 0 2)) (uniform 4))
  (check-equal? (compiler-dist (sliceE (bitsE 4) 1 4)) (uniform 8))
  ;; slicing recovers what was concatenated
  (check-equal? (compiler (letE 's (bitsE 2)
                                (eqE (sliceE (concatE (natE 3) (varE 's) 2) 0 2) (varE 's))))
                1)
  (check-equal? (compiler (letE 's (bitsE 2)
                                (eqE (sliceE (concatE (natE 3) (varE 's) 2) 2 4) (natE 3))))
                1))

(test-case "step 5: preview of the stream-cipher game sequence"
  ;; Adversary sends m0 = 0 and m1 = 1 and outputs 1 iff the halves differ.
  (define (game pad m) (halves-differ (xorE pad (natE m))))
  (define (prg-pad) (letE 's (bitsE 2) (concatE (varE 's) (varE 's) 2)))
  ;; G0: real pad, m0; H0: random pad, m0; H1: random pad, m1; G1: real pad, m1
  (check-equal? (compiler (letE 'p (prg-pad) (game (varE 'p) 0))) 0)
  (check-equal? (compiler (letE 'p (bitsE 4) (game (varE 'p) 0))) 3/4)
  (check-equal? (compiler (letE 'p (bitsE 4) (game (varE 'p) 1))) 3/4)
  (check-equal? (compiler (letE 'p (prg-pad) (game (varE 'p) 1))) 1))


;; # STEP 6: ifE ON NUMBERS

(test-case "step 6: ifE chooses between numbers"
  (check-equal? (compiler-dist (ifE (flipE 1/2) (natE 0) (natE 3))) (hash 0 1/2 3 1/2))
  (check-equal? (compiler-dist (ifE (flipE 1/4) (natE 5) (natE 5))) (hash 5 1))
  (check-equal? (compiler-dist (ifE (flipE 1/3) #t (natE 2))) (hash 1 1/3 2 2/3))
  (check-equal? (compiler-dist (ifE (flipE 1/3) (bitsE 1) (natE 3)))
                (hash 0 1/6 1 1/6 3 2/3)))

(test-case "step 6: OTP hides a message chosen by a secret bit"
  (check-equal? (compiler-dist (letE 'b (flipE 1/2)
                                     (xorE (bitsE 2) (ifE (varE 'b) (natE 1) (natE 2)))))
                (uniform 4))
  ;; the ciphertext says nothing about b: Pr[c = 0 and b] = 1/2 · 1/4
  (check-equal? (compiler (letE 'b (flipE 1/2)
                                (andE (varE 'b)
                                      (eqE (xorE (bitsE 2) (ifE (varE 'b) (natE 1) (natE 2)))
                                           (natE 0)))))
                1/8))


;; # P1a AGAINST THE REFERENCE

;; Small operands: constants, bit strings, a biased Boolean, a constant Boolean
(define leaves
  (list (natE 0) (natE 1) (natE 2) (natE 3)
        (bitsE 1) (bitsE 2) (flipE 1/3) #t))

;; Every one-step combination of two leaves
(define programs
  (append leaves
          (for*/list ([a leaves] [b leaves]) (xorE a b))
          (for*/list ([a leaves] [b leaves] [w '(0 1 2)]) (concatE a b w))
          (for*/list ([a leaves] [r '((0 1) (0 2) (1 2) (1 3))])
            (sliceE a (first r) (second r)))
          (for*/list ([a leaves] [b leaves]) (ifE (flipE 1/2) a b))))

(test-case "P1a: compiler-dist matches the reference on every small program"
  (for ([p programs])
    (define d (compiler-dist p))
    (check-equal? d (reference-dist p) (~a p))
    (check-equal? (apply + (hash-values d)) 1 (~a p))))

(test-case "P1a: eqE between small programs and leaves matches the reference"
  (for* ([p programs] [l leaves])
    (define q (eqE p l))
    (check-equal? (compiler q) (hash-ref (reference-dist q) #t 0) (~a q))))

(test-case "P1a: let-bound values are shared"
  (for ([p programs])
    (define q (letE 'v p (eqE (varE 'v) (varE 'v))))
    (check-equal? (compiler q) 1 (~a q))))


;; ===========================================================================
;; P1b STEPS 7–10
;; ===========================================================================
;; point : Natural -> (Hash Natural Number)
(define (point v) (hash v 1))

;; within : Number (-> X) -> (U X 'timeout)
;; Runs thunk, giving up after secs seconds; an exception is returned as a value.
(define (within secs thunk)
  (define ch (make-channel))
  (define t (thread (λ () (channel-put ch (with-handlers ([exn:fail? values]) (thunk))))))
  (define r (sync/timeout secs ch))
  (unless r (kill-thread t))
  (or r 'timeout))


;; # STEP 7: liftE END TO END

(test-case "step 7: lifted field arithmetic on uniform values"
  ;; multiplying by a unit permutes F_7
  (check-equal? (compiler-dist (liftE (λ (v) (modulo (* 3 v) 7)) (list (uniformE 7)))) (uniform 7))
  ;; a product of two independent uniform values is 0 iff a factor is: 1 − (4/5)^2
  (check-equal? (compiler (liftE (λ (a b) (= 0 (modulo (* a b) 5))) (list (uniformE 5) (uniformE 5))))
                9/25)
  ;; a lifted predicate
  (check-equal? (compiler (liftE (λ (v) (< v 3)) (list (uniformE 10)))) 3/10))

(test-case "step 7: a shared argument stays correlated"
  ;; squares mod 7: 0 once, and 1, 2, 4 twice each
  (check-equal? (compiler-dist (letE 'r (uniformE 7)
                                     (liftE (λ (a b) (modulo (* a b) 7)) (list (varE 'r) (varE 'r)))))
                (hash 0 1/7 1 2/7 2 2/7 4 2/7)))

(test-case "step 7: liftE on bit strings agrees with the bit-level forms"
  (check-equal? (compiler-dist (liftE (λ (v) (modulo (+ v 1) 4)) (list (bitsE 2)))) (uniform 4))
  (check-equal? (compiler (letE 'a (bitsE 3)
                                (letE 'b (bitsE 3)
                                      (eqE (liftE bitwise-xor (list (varE 'a) (varE 'b)))
                                           (xorE (varE 'a) (varE 'b))))))
                1))


;; # STEP 8: uniformE

(test-case "step 8: uniformE is uniform"
  (for ([p (in-range 1 13)])
    (check-equal? (compiler-dist (uniformE p)) (uniform p) (~a p)))
  (check-equal? (compiler (eqE (uniformE 101) (natE 7))) 1/101)
  (check-equal? (compiler (eqE (uniformE 101) (natE 101))) 0))


;; # STEP 9: FLIP ORDER CHANGES BDD SIZE, NOT PROBABILITY

;; bits-from : (Listof Symbol) -> CryptPPL
;; A number whose bit i is the Boolean bound to the i-th name.
(define (bits-from ids)
  (for/fold ([acc (natE 0)]) ([id ids] [i (in-naturals)])
    (concatE (varE id) acc i)))

;; equality-program : Natural ((Listof Symbol) (Listof Symbol) -> (Listof Symbol)) -> CryptPPL
;; Binds each name to a fair flip in the given order, then tests x = y.
(define (equality-program n order)
  (define xs (for/list ([i n]) (string->symbol (format "x~a" i))))
  (define ys (for/list ([i n]) (string->symbol (format "y~a" i))))
  (foldr (λ (id body) (letE id (flipE 1/2) body))
         (eqE (bits-from xs) (bits-from ys))
         (order xs ys)))

(define (interleaved xs ys) (append* (map list xs ys)))
(define (blocked xs ys) (append xs ys))

(test-case "step 9: both orders give the same probability"
  (for ([n '(2 4 8)])
    (check-equal? (compiler (equality-program n interleaved)) (/ 1 (expt 2 n)))
    (check-equal? (compiler (equality-program n blocked)) (/ 1 (expt 2 n)))))


;; # STEP 10: compiler-dist VISITS ONLY REACHABLE VALUES
;; These are wide results with few possible values. Enumerating all 2^w bit
;; patterns would take hours, so each check gives up after 10 seconds.

(test-case "step 10: a 31-bit result with two possible values"
  (check-equal? (within 10 (λ () (compiler-dist (concatE (bitsE 1) (natE 0) 30))))
                (hash 0 1/2 (expt 2 30) 1/2)))

(test-case "step 10: a lifted function with large outputs"
  (check-equal? (within 10 (λ () (compiler-dist (liftE (λ (v) (* v 1000003)) (list (bitsE 3))))))
                (for/hash ([v 8]) (values (* v 1000003) 1/8))))

(test-case "step 10: Boolean results are unchanged"
  (check-equal? (compiler-dist (flipE 1/3)) (hash #t 1/3 #f 2/3))
  (check-equal? (compiler-dist #t) (hash #t 1)))


;; # stat-dist

(test-case "stat-dist is half the L1 distance between two distributions"
  (check-equal? (stat-dist (hash 0 1/2 1 1/2) (hash 0 1/2 1 1/2)) 0)
  (check-equal? (stat-dist (hash 0 1) (hash 1 1)) 1)
  (check-equal? (stat-dist (hash #t 1/3 #f 2/3) (hash #t 1/2 #f 1/2)) 1/6)
  ;; G(s) = s ‖ s against a uniform 4-bit string: the best distinguisher's advantage
  (check-equal? (stat-dist (compiler-dist (letE 's (bitsE 2) (concatE (varE 's) (varE 's) 2)))
                           (compiler-dist (bitsE 4)))
                3/4)
  ;; symmetric
  (check-equal? (stat-dist (hash 0 1/4 1 3/4) (hash 0 1)) (stat-dist (hash 0 1) (hash 0 1/4 1 3/4))))
