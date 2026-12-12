#lang racket
;; Correctness: every CryptPPL form, printed as an exact distribution.
;; Run with:  racket correctness/cryptppl-test.rkt
;; roulette-test.rkt runs the same programs in Roulette, with the same labels,
;; so the two outputs can be compared line by line. Each line here also
;; shows the hand-computed answer and ✓ or ✗.
(require cryptppl/pipeline)

;; # Printing

;; key<? : (U Boolean Natural) (U Boolean Natural) -> Boolean
;; #t before #f, then numbers in increasing order.
(define (key<? a b)
  (cond [(and (boolean? a) (boolean? b)) (and a (not b))]
        [(boolean? a) #t]
        [(boolean? b) #f]
        [else (< a b)]))

;; fmt : (Hash (U Boolean Natural) Number) -> String
(define (fmt d)
  (string-join (for/list ([k (sort (hash-keys d) key<?)])
                 (format "~a ↦ ~a" k (hash-ref d k)))
               ", "))

(define failures 0)

;; show : String CryptPPL (Hash (U Boolean Natural) Number) -> Void
(define (show label prog expected)
  (define d (compiler-dist prog))
  (define ok? (equal? d expected))
  (unless ok? (set! failures (add1 failures)))
  (printf "~a\n    CryptPPL: ~a\n    expected: ~a ~a\n" label (fmt d) (fmt expected) (if ok? "✓" "✗")))

;; uniform-dist : Natural -> Hash
(define (uniform-dist n) (for/hash ([i n]) (values i (/ 1 n))))

;; # The forms

(show "1. flipE: (flip 1/3)"
      (flipE 1/3)
      (hash #t 1/3 #f 2/3))

(show "2. notE: (not (flip 1/3))"
      (notE (flipE 1/3))
      (hash #t 2/3 #f 1/3))

(show "3. andE: (and (flip 1/2) (flip 1/3))"
      (andE (flipE 1/2) (flipE 1/3))
      (hash #t 1/6 #f 5/6))

(show "4. orE: (or (flip 1/2) (flip 1/3))"
      (orE (flipE 1/2) (flipE 1/3))
      (hash #t 2/3 #f 1/3))

(show "5a. xorE on Booleans: (xor (flip 1/2) (flip 1/3))"
      (xorE (flipE 1/2) (flipE 1/3))
      (hash #t 1/2 #f 1/2))

(show "5b. xorE on numbers: (xor (bits 2) 2)"
      (xorE (bitsE 2) (natE 2))
      (uniform-dist 4))

(show "5c. xorE on a biased number: (xor (concat (flip 1/3) (flip 1/4) 1) 2)"
      (xorE (concatE (flipE 1/3) (flipE 1/4) 1) (natE 2))
      (hash 0 1/4 1 1/12 2 1/2 3 1/6))

(show "6a. varE, letE: one shared coin, (let x = (flip 1/3) in (and x x))"
      (letE 'x (flipE 1/3) (andE (varE 'x) (varE 'x)))
      (hash #t 1/3 #f 2/3))

(show "6b. varE, letE: x xor x is never true"
      (letE 'x (flipE 1/2) (xorE (varE 'x) (varE 'x)))
      (hash #f 1))

(show "7a. ifE on Booleans: (if (flip 1/2) (flip 1/3) (flip 1/4))"
      (ifE (flipE 1/2) (flipE 1/3) (flipE 1/4))
      (hash #t 7/24 #f 17/24))

(show "7b. ifE on numbers: (if (flip 1/2) 0 3)"
      (ifE (flipE 1/2) (natE 0) (natE 3))
      (hash 0 1/2 3 1/2))

(show "8. natE: 5"
      (natE 5)
      (hash 5 1))

(show "9a. eqE on constants: (eq 5 5)"
      (eqE (natE 5) (natE 5))
      (hash #t 1))

(show "9b. eqE, a coin as a number: (eq (flip 1/3) 1)"
      (eqE (flipE 1/3) (natE 1))
      (hash #t 1/3 #f 2/3))

(show "9c. eqE on two random numbers: (eq (bits 2) (bits 2))"
      (eqE (bitsE 2) (bitsE 2))
      (hash #t 1/4 #f 3/4))

(show "10. bitsE: (bits 3)"
      (bitsE 3)
      (uniform-dist 8))

(show "11a. concatE: (concat (bits 1) (bits 2) 2)"
      (concatE (bitsE 1) (bitsE 2) 2)
      (uniform-dist 8))

(show "11b. concatE: s ‖ s for s = (bits 2)"
      (letE 's (bitsE 2) (concatE (varE 's) (varE 's) 2))
      (hash 0 1/4 5 1/4 10 1/4 15 1/4))

(show "11c. concatE, constants: (concat 1 2 2)"
      (concatE (natE 1) (natE 2) 2)
      (hash 6 1))

(show "11d. concatE, biased high bit: (concat (flip 1/3) 2 2)"
      (concatE (flipE 1/3) (natE 2) 2)
      (hash 2 2/3 6 1/3))

(show "12a. sliceE: (slice 13 1 3)"
      (sliceE (natE 13) 1 3)
      (hash 2 1))

(show "12b. sliceE: (slice (bits 4) 1 3)"
      (sliceE (bitsE 4) 1 3)
      (uniform-dist 4))

(show "12c. sliceE of a biased bit: (slice (concat (flip 1/3) 0 2) 2 3)"
      (sliceE (concatE (flipE 1/3) (natE 0) 2) 2 3)
      (hash 0 2/3 1 1/3))

(show "13a. liftE: 3u mod 7 for u = (uniform 7)"
      (liftE (λ (v) (modulo (* 3 v) 7)) (list (uniformE 7)))
      (uniform-dist 7))

(show "13b. liftE: u < 3 for u = (uniform 10)"
      (liftE (λ (v) (< v 3)) (list (uniformE 10)))
      (hash #t 3/10 #f 7/10))

(show "13c. liftE, one variable used twice: r = r for r = (uniform 3)"
      (letE 'r (uniformE 3)
            (liftE (λ (a b) (= a b)) (list (varE 'r) (varE 'r))))
      (hash #t 1))

(show "13d. liftE, two arguments: (a + b) mod 3 for a, b = (uniform 3)"
      (liftE (λ (a b) (modulo (+ a b) 3)) (list (uniformE 3) (uniformE 3)))
      (uniform-dist 3))

(show "14. uniformE: (uniform 5)"
      (uniformE 5)
      (uniform-dist 5))

(show "15a. observeE: x given x or y, for two fair coins"
      (letE 'x (flipE 1/2)
            (letE 'y (flipE 1/2)
                  (letE 'o (observeE (orE (varE 'x) (varE 'y)))
                        (varE 'x))))
      (hash #t 2/3 #f 1/3))

(show "15b. observeE on a number: u given u even, for u = (uniform 6)"
      (letE 'u (uniformE 6)
            (letE 'o (observeE (liftE (λ (v) (even? v)) (list (varE 'u))))
                  (varE 'u)))
      (hash 0 1/3 2 1/3 4 1/3))

(printf "\n~a\n" (if (zero? failures)
                     "All forms match their hand-computed distributions."
                     (format "~a form(s) did not match." failures)))
