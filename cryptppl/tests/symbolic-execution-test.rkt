#lang racket
;; Tests for symbolic-execution.rkt: CryptPPL -> (values Value WeightTable Formula).
(require rackunit
         cryptppl/syntax
         cryptppl/formula
         cryptppl/bitvector
         cryptppl/symbolic-execution)

;; se : CryptPPL -> (List Value (Hash Var Number))
;; The value and weights of symbolic-execution, for comparison; the
;; observation (the third value) is tested in observe-test.rkt.
(define (se e)
  (call-with-values (λ () (symbolic-execution e)) (λ (v w obs) (list v w))))


;; # SYMBOLIC EXECUTION

;; A single flip becomes one fresh variable
(check-equal? (se (flipE 1/3))
              (list (varF 0) (hash 0 1/3)))

;; not wraps the subformula
(check-equal? (se (notE (flipE 1/4)))
              (list (notF (varF 0)) (hash 0 1/4)))

;; Two flips get two different variables
(check-equal? (se (andE (flipE 1/3) (flipE 1/5)))
              (list (andF (varF 0) (varF 1)) (hash 0 1/3 1 1/5)))

(check-equal? (se (orE (flipE 1/3) (flipE 1/5)))
              (list (orF (varF 0) (varF 1)) (hash 0 1/3 1 1/5)))

;; xor is a primitive formula
(check-equal? (se (xorE (flipE 1/2) (flipE 1/3)))
              (list (xorF (varF 0) (varF 1)) (hash 0 1/2 1 1/3)))

;; if runs the condition once (three variables, not four) and shares its formula
(check-equal? (se (ifE (flipE 1/2) (flipE 1/3) (flipE 1/4)))
              (list (orF (andF (varF 0) (varF 1))
                         (andF (notF (varF 0)) (varF 2)))
                    (hash 0 1/2 1 1/3 2 1/4)))

;; Variables are numbered left to right
(check-equal? (se (andE (orE (flipE 1/2) (flipE 1/3)) (flipE 1/4)))
              (list (andF (orF (varF 0) (varF 1)) (varF 2))
                    (hash 0 1/2 1 1/3 2 1/4)))

;; let shares one variable instead of creating a new one
(check-equal? (se (letE 'x (flipE 1/2) (andE (varE 'x) (notE (varE 'x)))))
              (list (andF (varF 0) (notF (varF 0))) (hash 0 1/2)))

;; Nested lets
(check-equal? (se (letE 'x (flipE 1/2)
                        (letE 'y (flipE 1/2)
                              (orE (varE 'x) (varE 'y)))))
              (list (orF (varF 0) (varF 1)) (hash 0 1/2 1 1/2)))

;; A let can bind a compound formula, not just a variable
(check-equal? (se (letE 'x (andE (flipE 1/2) (flipE 1/3))
                        (notE (varE 'x))))
              (list (notF (andF (varF 0) (varF 1))) (hash 0 1/2 1 1/3)))

;; An unused let still creates its variable
(check-equal? (se (letE 'x (flipE 1/2) (flipE 1/3)))
              (list (varF 1) (hash 0 1/2 1 1/3)))

;; An inner let shadows an outer one with the same name
(check-equal? (se (letE 'x (flipE 1/2)
                        (letE 'x (flipE 1/3) (varE 'x))))
              (list (varF 1) (hash 0 1/2 1 1/3)))

;; Numbering restarts at 0 for each program, even after a larger one
(void (se (andE (flipE 1/2) (andE (flipE 1/2) (flipE 1/2)))))
(check-equal? (se (flipE 1/3)) (list (varF 0) (hash 0 1/3)))

;; An unbound variable is an error
(check-exn exn:fail? (λ () (symbolic-execution (varE 'z))))


;; # SMART CONSTRUCTORS, THROUGH SYMBOLIC EXECUTION

;; Constants are programs too
(check-equal? (se #t) (list #t (hash)))
(check-equal? (se #f) (list #f (hash)))

;; and: #t is the identity, #f absorbs (the flip still creates its variable)
(check-equal? (se (andE #t (flipE 1/2))) (list (varF 0) (hash 0 1/2)))
(check-equal? (se (andE (flipE 1/2) #t)) (list (varF 0) (hash 0 1/2)))
(check-equal? (se (andE #f (flipE 1/2))) (list #f (hash 0 1/2)))
(check-equal? (se (andE (flipE 1/2) #f)) (list #f (hash 0 1/2)))

;; or: #f is the identity, #t absorbs
(check-equal? (se (orE #f (flipE 1/2))) (list (varF 0) (hash 0 1/2)))
(check-equal? (se (orE (flipE 1/2) #t)) (list #t (hash 0 1/2)))

;; xor: #f is the identity, #t negates
(check-equal? (se (xorE (flipE 1/2) #f)) (list (varF 0) (hash 0 1/2)))
(check-equal? (se (xorE #t (flipE 1/2))) (list (notF (varF 0)) (hash 0 1/2)))

;; not: constants flip, double negation cancels
(check-equal? (se (notE #t)) (list #f (hash)))
(check-equal? (se (notE (notE (flipE 1/2)))) (list (varF 0) (hash 0 1/2)))

;; The same object: x ∧ x = x, x ∨ x = x, x ⊕ x = #f
(check-equal? (se (letE 'x (flipE 1/2) (andE (varE 'x) (varE 'x))))
              (list (varF 0) (hash 0 1/2)))
(check-equal? (se (letE 'x (flipE 1/2) (orE (varE 'x) (varE 'x))))
              (list (varF 0) (hash 0 1/2)))
(check-equal? (se (letE 'x (flipE 1/2) (xorE (varE 'x) (varE 'x))))
              (list #f (hash 0 1/2)))

;; Equal-looking but separate coins are not merged
(check-equal? (se (andE (flipE 1/2) (flipE 1/2)))
              (list (andF (varF 0) (varF 1)) (hash 0 1/2 1 1/2)))

;; A constant condition picks its branch (both branches still run)
(check-equal? (se (ifE #t (flipE 1/3) (flipE 1/4)))
              (list (varF 0) (hash 0 1/3 1 1/4)))
(check-equal? (se (ifE #f (flipE 1/3) (flipE 1/4)))
              (list (varF 1) (hash 0 1/3 1 1/4)))

;; Constant branches: if c then #t else #f is c, if c then #f else #t is ¬c
(check-equal? (se (ifE (flipE 1/2) #t #f)) (list (varF 0) (hash 0 1/2)))
(check-equal? (se (ifE (flipE 1/2) #f #t)) (list (notF (varF 0)) (hash 0 1/2)))

;; One-time pad with a constant message: each ciphertext bit is just a key bit
(check-equal? (se (letE 'k (flipE 1/2) (xorE (varE 'k) #f)))
              (list (varF 0) (hash 0 1/2)))
(check-equal? (se (letE 'k (flipE 1/2) (xorE (varE 'k) #t)))
              (list (notF (varF 0)) (hash 0 1/2)))

;; Simplification preserves sharing: ¬¬x returns the original x object
(let-values ([(phi w obs) (symbolic-execution
                       (letE 'x (flipE 1/2)
                             (andE (varE 'x) (notE (notE (varE 'x))))))])
  (check-equal? phi (varF 0)))


;; # P1 STEP 1: VALUES AND TYPE CHECKING

;; as-bv: a Boolean becomes a 1-bit number; a BV is returned as is
(check-equal? (as-bv #t) (BV (list #t)))
(check-equal? (as-bv #f) (BV (list #f)))
(check-equal? (as-bv (varF 0)) (BV (list (varF 0))))
(check-equal? (as-bv (andF (varF 0) (varF 1))) (BV (list (andF (varF 0) (varF 1)))))
(let ([v (BV (list #t #f #t))])
  (check-eq? (as-bv v) v))

;; as-formula: a Formula is returned as is; a BV is an error
(check-equal? (as-formula #t 'test) #t)
(check-equal? (as-formula (andF (varF 0) (varF 1)) 'test) (andF (varF 0) (varF 1)))
(check-exn exn:fail? (λ () (as-formula (BV '()) 'test)))
(check-exn exn:fail? (λ () (as-formula (BV (list #t)) 'test)))

;; The error names the construct that needed a Boolean
(check-exn #rx"andE" (λ () (as-formula (BV '()) 'andE)))

(test-case "step 1: a number where a Boolean is required fails in symbolic execution"
  ;; With as-formula in place, these fail inside se, naming the construct,
  ;; instead of building a Formula that contains a BV.
  (check-exn #rx"notE" (λ () (symbolic-execution (notE (natE 1)))))
  (check-exn #rx"ifE"  (λ () (symbolic-execution (ifE (natE 1) #t #f))))
  ;; andE and orE stay Boolean-only
  (check-exn #rx"andE" (λ () (symbolic-execution (andE (natE 1) (flipE 1/2)))))
  (check-exn #rx"orE"  (λ () (symbolic-execution (orE (flipE 1/2) (natE 1))))))
;; xorE and ifE branches accept numbers from Steps 4 and 6 (tests below)


;; # P1 STEP 2: natE AND eqE

(test-case "step 2: a constant number allocates no variables"
  (check-equal? (se (natE 0)) (list (BV '()) (hash)))
  (check-equal? (se (natE 5)) (list (BV '(#t #f #t)) (hash)))
  (check-equal? (se (natE 8)) (list (BV '(#f #f #f #t)) (hash))))

(test-case "step 2: let binds a number like any other value"
  (check-equal? (se (letE 'n (natE 5) (varE 'n))) (list (BV '(#t #f #t)) (hash)))
  (check-equal? (se (letE 'n (natE 5) (eqE (varE 'n) (varE 'n)))) (list #t (hash))))

(test-case "step 2: equality of constants simplifies to a terminal"
  (check-equal? (se (eqE (natE 5) (natE 5))) (list #t (hash)))
  (check-equal? (se (eqE (natE 5) (natE 4))) (list #f (hash)))
  (check-equal? (se (eqE (natE 0) (natE 0))) (list #t (hash))))

(test-case "step 2: a coin compared with a number"
  ;; with 1 it is the coin, with 0 its negation, with 2 impossible
  (check-equal? (se (eqE (flipE 1/3) (natE 1))) (list (varF 0) (hash 0 1/3)))
  (check-equal? (se (eqE (flipE 1/3) (natE 0))) (list (notF (varF 0)) (hash 0 1/3)))
  (check-equal? (se (eqE (flipE 1/3) (natE 2))) (list #f (hash 0 1/3))))

(test-case "step 2: eqE evaluates its operands left to right"
  (check-equal? (se (eqE (flipE 1/3) (flipE 1/4)))
                (list (notF (xorF (varF 0) (varF 1))) (hash 0 1/3 1 1/4))))

(test-case "step 2: malformed constants (only if natE validates)"
  (check-exn exn:fail? (λ () (symbolic-execution (natE -1))))
  (check-exn exn:fail? (λ () (symbolic-execution (natE 1/2))))
  (check-exn exn:fail? (λ () (symbolic-execution (natE 'five)))))


;; ===========================================================================
;; P1a STEPS 3–6
;; ===========================================================================

(define x (varF 0))
(define y (varF 1))
(define z (varF 2))


;; # STEP 3: bitsE

(test-case "step 3: bitsE allocates one fair flip per bit, lowest bit first"
  (check-equal? (se (bitsE 0)) (list (BV '()) (hash)))
  (check-equal? (se (bitsE 1)) (list (BV (list x)) (hash 0 1/2)))
  ;; three distinct variables, not one variable repeated
  (check-equal? (se (bitsE 3)) (list (BV (list x y z)) (hash 0 1/2 1 1/2 2 1/2))))

(test-case "step 3: numbering continues across bitsE and flipE"
  (check-equal? (se (eqE (bitsE 2) (flipE 1/3)))
                (list (andF (notF (xorF x z)) (notF y))
                      (hash 0 1/2 1 1/2 2 1/3))))

(test-case "step 3: a let-bound bitsE is one value"
  (check-equal? (se (letE 'k (bitsE 2) (eqE (varE 'k) (varE 'k))))
                (list #t (hash 0 1/2 1 1/2))))

(test-case "step 3: two bitsE are independent"
  (check-equal? (se (eqE (bitsE 1) (bitsE 1)))
                (list (notF (xorF x y)) (hash 0 1/2 1 1/2))))

(test-case "step 3: malformed sizes"
  (check-exn #rx"bitsE" (λ () (symbolic-execution (bitsE -1))))
  (check-exn #rx"bitsE" (λ () (symbolic-execution (bitsE 1/2))))
  (check-exn #rx"bitsE" (λ () (symbolic-execution (bitsE 'four)))))

(test-case "step 3: a bit string is a number, not a Boolean"
  (check-exn #rx"notE" (λ () (symbolic-execution (notE (bitsE 1)))))
  (check-exn #rx"ifE"  (λ () (symbolic-execution (ifE (bitsE 1) #t #f)))))


;; # STEP 4: xorE ON NUMBERS

(test-case "step 4: xor of constants"
  (check-equal? (se (xorE (natE 5) (natE 3))) (list (nat->bv 6) (hash)))
  (check-equal? (se (xorE (natE 5) (natE 5))) (list (BV '()) (hash))))

(test-case "step 4: one-time pad with a constant message"
  ;; key [x, y] ⊕ message 10: bit 0 copies, bit 1 negates
  (check-equal? (se (letE 'k (bitsE 2) (xorE (varE 'k) (natE 2))))
                (list (BV (list x (notF y))) (hash 0 1/2 1 1/2))))

(test-case "step 4: a Boolean xor a number is a 1-bit number"
  (check-equal? (se (xorE (flipE 1/2) (natE 2)))
                (list (BV (list x #t)) (hash 0 1/2))))

(test-case "step 4: xor of two Booleans is still Boolean"
  (check-equal? (se (xorE (flipE 1/2) (flipE 1/3)))
                (list (xorF x y) (hash 0 1/2 1 1/3))))

(test-case "step 4: a bound key xor itself is 0"
  (check-equal? (se (letE 'k (bitsE 3) (xorE (varE 'k) (varE 'k))))
                (list (BV '()) (hash 0 1/2 1 1/2 2 1/2))))


;; # STEP 5: concatE AND sliceE

(test-case "step 5: concat and slice of constants"
  (check-equal? (se (concatE (natE 1) (natE 1) 2)) (list (nat->bv 5) (hash)))
  (check-equal? (se (sliceE (natE 13) 1 3)) (list (nat->bv 2) (hash)))
  ;; Booleans count as 1-bit numbers: 1 ‖ 1 = 11
  (check-equal? (se (concatE #t #t 1)) (list (nat->bv 3) (hash))))

(test-case "step 5: the toy PRG s ‖ s repeats the same variables"
  (check-equal? (se (letE 's (bitsE 2) (concatE (varE 's) (varE 's) 2)))
                (list (BV (list x y x y)) (hash 0 1/2 1 1/2))))

(test-case "step 5: concatE evaluates hi before lo"
  ;; hi gets variable 0, lo gets variable 1, but lo sits in the low bits
  (check-equal? (se (concatE (flipE 1/3) (flipE 1/4) 1))
                (list (BV (list y x)) (hash 0 1/3 1 1/4))))

(test-case "step 5: slicing a random string selects its variables"
  (check-equal? (se (sliceE (bitsE 4) 1 3))
                (list (BV (list y z)) (hash 0 1/2 1 1/2 2 1/2 3 1/2))))

(test-case "step 5: the halves of s ‖ s are equal as formulas"
  (check-equal? (se (letE 's (bitsE 2)
                          (letE 'c (concatE (varE 's) (varE 's) 2)
                                (eqE (sliceE (varE 'c) 0 2) (sliceE (varE 'c) 2 4)))))
                (list #t (hash 0 1/2 1 1/2))))

(test-case "step 5: malformed widths and ranges"
  (check-exn #rx"concatE" (λ () (symbolic-execution (concatE (natE 1) (natE 1) -1))))
  (check-exn #rx"concatE" (λ () (symbolic-execution (concatE (natE 1) (natE 1) 1/2))))
  (check-exn #rx"sliceE"  (λ () (symbolic-execution (sliceE (natE 13) 3 1))))
  (check-exn #rx"sliceE"  (λ () (symbolic-execution (sliceE (natE 13) -1 2)))))


;; # STEP 6: ifE ON NUMBERS

(test-case "step 6: a constant condition picks a number"
  (check-equal? (se (ifE #t (natE 5) (natE 3))) (list (nat->bv 5) (hash)))
  (check-equal? (se (ifE #f (natE 5) (natE 3))) (list (nat->bv 3) (hash))))

(test-case "step 6: if c then 0 else 3"
  ;; each bit is (c ∧ #f) ∨ (¬c ∧ #t) = ¬c
  (check-equal? (se (ifE (flipE 1/2) (natE 0) (natE 3)))
                (list (BV (list (notF x) (notF x))) (hash 0 1/2))))

(test-case "step 6: a Boolean branch counts as a 1-bit number"
  ;; if c then 1 else 2: bit 0 is c, bit 1 is ¬c
  (check-equal? (se (ifE (flipE 1/2) #t (natE 2)))
                (list (BV (list x (notF x))) (hash 0 1/2))))

(test-case "step 6: an adversary choosing a message with a bit b"
  (check-equal? (se (letE 'b (flipE 1/2) (ifE (varE 'b) (natE 1) (natE 0))))
                (list (BV (list x)) (hash 0 1/2))))

(test-case "step 6: Boolean ifE is unchanged"
  (check-equal? (se (ifE (flipE 1/2) (flipE 1/3) (flipE 1/4)))
                (list (orF (andF x y) (andF (notF x) z))
                      (hash 0 1/2 1 1/3 2 1/4))))


;; ===========================================================================
;; P1b STEPS 7–8: liftE AND uniformE
;; ===========================================================================
;; weights : CryptPPL -> (Hash Var Number)
(define (weights e) (second (se e)))

;; # STEP 7: liftE

(test-case "step 7: liftE on constants folds and allocates nothing"
  (check-equal? (se (liftE + (list (natE 3) (natE 4)))) (list (nat->bv 7) (hash)))
  (check-equal? (se (liftE (λ () 7) '())) (list (nat->bv 7) (hash)))
  (check-equal? (se (liftE < (list (natE 3) (natE 5)))) (list #t (hash))))

(test-case "step 7: a Boolean argument counts as a 1-bit number"
  (check-equal? (se (liftE (λ (v) (= v 1)) (list (flipE 1/3)))) (list x (hash 0 1/3)))
  (check-equal? (se (liftE (λ (v) (= v 0)) (list (flipE 1/3)))) (list (notF x) (hash 0 1/3))))

(test-case "step 7: arguments are evaluated left to right"
  (check-equal? (weights (liftE + (list (flipE 1/3) (flipE 1/4)))) (hash 0 1/3 1 1/4)))

(test-case "step 7: a numeric liftE is not a Boolean"
  (check-exn #rx"notE" (λ () (symbolic-execution (notE (liftE (λ () 3) '()))))))

(test-case "step 7: malformed liftE"
  (check-exn #rx"liftE" (λ () (symbolic-execution (liftE 5 '()))))
  (check-exn #rx"liftE" (λ () (symbolic-execution (liftE (λ (a) a) (natE 1)))))
  (check-exn #rx"liftE" (λ () (symbolic-execution (liftE (λ (a) a) (list (natE 1) (natE 2)))))))


;; # STEP 8: uniformE

(test-case "step 8: uniformE allocates a chain of p − 1 flips"
  (check-equal? (se (uniformE 1)) (list (BV '()) (hash)))
  (check-equal? (weights (uniformE 2)) (hash 0 1/2))
  (check-equal? (weights (uniformE 3)) (hash 0 1/3 1 1/2))
  (check-equal? (weights (uniformE 5)) (hash 0 1/5 1 1/4 2 1/3 3 1/2)))

(test-case "step 8: uniformE 2 is ¬f₀ (outcome 0 is f₀, outcome 1 is ¬f₀)"
  (check-equal? (se (uniformE 2)) (list (BV (list (notF x))) (hash 0 1/2))))

(test-case "step 8: the result has as many bits as p − 1 needs"
  (check-equal? (bv-width (first (se (uniformE 5)))) 3)
  (check-equal? (bv-width (first (se (uniformE 101)))) 7))

(test-case "step 8: numbering continues after uniformE"
  (check-equal? (weights (eqE (uniformE 3) (flipE 1/7))) (hash 0 1/3 1 1/2 2 1/7)))

(test-case "step 8: malformed moduli"
  (check-exn #rx"uniformE" (λ () (symbolic-execution (uniformE 0))))
  (check-exn #rx"uniformE" (λ () (symbolic-execution (uniformE -3))))
  (check-exn #rx"uniformE" (λ () (symbolic-execution (uniformE 5/2)))))


;; # flipE checks its probability

(test-case "flipE needs an exact probability between 0 and 1"
  (check-exn #rx"flipE" (λ () (symbolic-execution (flipE 2))))
  (check-exn #rx"flipE" (λ () (symbolic-execution (flipE -1/2))))
  (check-exn #rx"flipE" (λ () (symbolic-execution (flipE 0.5))))
  (check-exn #rx"flipE" (λ () (symbolic-execution (flipE 'half))))
  ;; the ends are fine
  (check-equal? (se (flipE 0)) (list (varF 0) (hash 0 0)))
  (check-equal? (se (flipE 1)) (list (varF 0) (hash 0 1))))
