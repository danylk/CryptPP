#lang roulette/example/disrupt
;; Correctness: the same programs as cryptppl-test.rkt, in Roulette's Disrupt.
;; Run with:  racket correctness/roulette-test.rkt
;; Both Roulette and CryptPPL print exact rationals (1/3);
;; compare the two outputs line by line.
;; Bit strings are lists of Booleans, lowest bit first, as in CryptPPL.

(define-syntax-rule (show label e)
  (printf "~a\n    Roulette: ~a\n" label (query e)))

;; bits : Natural -> (Listof Boolean), n fair bits
(define (bits n) (for/list ([i n]) (flip 1/2)))

;; nat : Natural Natural -> (Listof Boolean), the w-bit constant n
(define (nat n w) (for/list ([i w]) (bitwise-bit-set? n i)))

;; ->nat : (Listof Boolean) -> Natural
;; Uses this module's + (which Roulette lifts over random values), not
;; for/sum, whose + comes from plain Racket and rejects symbolic numbers.
(define (->nat bs)
  (let loop ([bs bs] [weight 1])
    (if (null? bs)
        0
        (+ (if (car bs) weight 0) (loop (cdr bs) (* 2 weight))))))

;; bxor : (Listof Boolean) (Listof Boolean) -> (Listof Boolean)
(define (bxor a b) (map (λ (x y) (not (equal? x y))) a b))

;; slice : (Listof Boolean) Natural Natural -> (Listof Boolean)
(define (slice bs lo hi)
  (for/list ([b bs] [i (in-naturals)] #:when (and (<= lo i) (< i hi))) b))

;; uniform : PositiveInteger -> Natural
(define (uniform p) (make-categorical (for/list ([i p]) (cons i (/ 1 p)))))

(show "1. flipE: (flip 1/3)"
      (flip 1/3))

(show "2. notE: (not (flip 1/3))"
      (not (flip 1/3)))

(show "3. andE: (and (flip 1/2) (flip 1/3))"
      (let ([a (flip 1/2)] [b (flip 1/3)]) (and a b)))

(show "4. orE: (or (flip 1/2) (flip 1/3))"
      (let ([a (flip 1/2)] [b (flip 1/3)]) (or a b)))

(show "5a. xorE on Booleans: (xor (flip 1/2) (flip 1/3))"
      (let ([a (flip 1/2)] [b (flip 1/3)]) (not (equal? a b))))

(show "5b. xorE on numbers: (xor (bits 2) 2)"
      (->nat (bxor (bits 2) (nat 2 2))))

(show "5c. xorE on a biased number: (xor (concat (flip 1/3) (flip 1/4) 1) 2)"
      (->nat (bxor (append (list (flip 1/4)) (list (flip 1/3))) (nat 2 2))))

(show "6a. varE, letE: one shared coin, (let x = (flip 1/3) in (and x x))"
      (let ([x (flip 1/3)]) (and x x)))

(show "6b. varE, letE: x xor x is never true"
      (let ([x (flip 1/2)]) (not (equal? x x))))

(show "7a. ifE on Booleans: (if (flip 1/2) (flip 1/3) (flip 1/4))"
      (let ([c (flip 1/2)] [t (flip 1/3)] [e (flip 1/4)]) (if c t e)))

(show "7b. ifE on numbers: (if (flip 1/2) 0 3)"
      (if (flip 1/2) 0 3))

(show "8. natE: 5"
      5)

(show "9a. eqE on constants: (eq 5 5)"
      (equal? 5 5))

(show "9b. eqE, a coin as a number: (eq (flip 1/3) 1)"
      (equal? (if (flip 1/3) 1 0) 1))

(show "9c. eqE on two random numbers: (eq (bits 2) (bits 2))"
      (equal? (->nat (bits 2)) (->nat (bits 2))))

(show "10. bitsE: (bits 3)"
      (->nat (bits 3)))

(show "11a. concatE: (concat (bits 1) (bits 2) 2)"
      (->nat (append (bits 2) (bits 1))))

(show "11b. concatE: s ‖ s for s = (bits 2)"
      (let ([s (bits 2)]) (->nat (append s s))))

(show "11c. concatE, constants: (concat 1 2 2)"
      (->nat (append (nat 2 2) (nat 1 1))))

(show "11d. concatE, biased high bit: (concat (flip 1/3) 2 2)"
      (->nat (append (nat 2 2) (list (flip 1/3)))))

(show "12a. sliceE: (slice 13 1 3)"
      (->nat (slice (nat 13 4) 1 3)))

(show "12b. sliceE: (slice (bits 4) 1 3)"
      (->nat (slice (bits 4) 1 3)))

(show "12c. sliceE of a biased bit: (slice (concat (flip 1/3) 0 2) 2 3)"
      (->nat (slice (append (nat 0 2) (list (flip 1/3))) 2 3)))

(show "13a. liftE: 3u mod 7 for u = (uniform 7)"
      (let ([u (uniform 7)]) (modulo (* 3 u) 7)))

(show "13b. liftE: u < 3 for u = (uniform 10)"
      (let ([u (uniform 10)]) (< u 3)))

(show "13c. liftE, one variable used twice: r = r for r = (uniform 3)"
      (let ([r (uniform 3)]) (= r r)))

(show "13d. liftE, two arguments: (a + b) mod 3 for a, b = (uniform 3)"
      (let ([a (uniform 3)] [b (uniform 3)]) (modulo (+ a b) 3)))

(show "14. uniformE: (uniform 5)"
      (uniform 5))

(show "15a. observeE: x given x or y, for two fair coins"
      (let ([x (flip 1/2)] [y (flip 1/2)])
        (observe! (or x y))
        x))

(show "15b. observeE on a number: u given u even, for u = (uniform 6)"
      (let ([u (uniform 6)])
        (observe! (= (modulo u 2) 0))
        u))
