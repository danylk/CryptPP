#lang racket

(require "formula.rkt" "bdd.rkt")

(provide (struct-out BV)
         nat->bv
         bv-width
         bv-pad
         bv-trim
         bv-truncate
         bv-eq
         bv-zip
         bv-concat
         bv-slice
         bv-ite
         bv-lift)

(struct BV (bits) #:transparent)
;; A BV is a (BV (Listof Formula))
;; Interpretation: a symbolic natural number, lsb being first
;; (BV '()) is 0

;; nat->bv : Natural -> BV
;; The binary representation of n, least significant bit first; 0 has no bits.
(define (nat->bv n)
  (BV (let loop ([n n])
        (if (zero? n) '() (cons (odd? n) (loop (quotient n 2)))))))

;; bv-width : BV -> Natural
;; The number of bits in x
(define (bv-width x)
  (length (BV-bits x)))

;; bv-pad : BV Natural -> BV
;; Adds #f high bits until x has width w; never shortens x
(define (bv-pad x w)
  (BV (append (BV-bits x) (make-list (max 0 (- w (length (BV-bits x)))) #f))))

;; bv-trim : BV -> BV
;; Drops #f high bits (only literal #f, only at the high end)
(define (bv-trim x)
  (BV (reverse (let loop ([l (reverse (BV-bits x))])
                 (if (and (pair? l) (eq? (car l) #f)) (loop (cdr l)) l)))))

;; bv-truncate : BV Natural -> BV
;; Keeps the k low bits of x; never lengthens x
(define (bv-truncate x k)
  (BV (let loop ([k k]
                 [b (BV-bits x)])
        (if (or (empty? b) (= k 0))
            '()
            (cons (car b) (loop (- k 1) (cdr b)))))))

;; bv-eq : BV BV -> Formula
;; The formula for "x and y are the same number": pad both to a common
;; width, then the conjunction of ¬(xᵢ ⊕ yᵢ) over every bit.
(define (bv-eq x y)
  (define w (max (bv-width x) (bv-width y)))
  (for/fold ([acc #t])
            ([a (in-list (BV-bits (bv-pad x w)))]
             [b (in-list (BV-bits (bv-pad y w)))])
    (mk-and acc (mk-not (mk-xor a b)))))

;; bv-zip : (Formula Formula -> Formula) BV BV -> BV
;; bitwise operation, then trim
(define (bv-zip op x y)
  (define w (max (bv-width x) (bv-width y)))
  (bv-trim (BV (map op (BV-bits (bv-pad x w)) (BV-bits (bv-pad y w))))))

;; bv-concat : BV BV Natural -> BV
;; hi · 2^w + (lo mod 2^w)
(define (bv-concat hi lo w)
  (bv-trim (BV (append (BV-bits (bv-pad (bv-truncate lo w) w))
                       (BV-bits hi)))))

;; bv-slice : BV Natural Natural -> BV
(define (bv-slice x lo hi)
  (define bs (BV-bits x))
  (define shift (BV (if (< lo (length bs)) (drop bs lo) '())))
  (bv-trim (bv-truncate shift (- hi lo))))


;; bv-ite : Formula BV BV -> BV
(define (bv-ite c x y)
  (bv-zip (λ (t e) (mk-ite c t e)) x y))


;; # Lifting Racket functions

;; settle : Formula -> (U Formula #f)
;; #f if phi can never be true, #t if it is always true, otherwise phi.
;; Compiling to a BDD finds contradictions that the smart constructors miss,
;; such as "r is 3 and r is 7".
(define (settle phi)
  (define b (knowledge-compilation phi))
  (cond [(eq? b #f) #f]
        [(eq? b #t) #t]
        [else phi]))

;; bv-cases : BV -> (Listof (Pair Natural Formula))
;; Every value x can take, paired with the formula "x is that value".
;; Values that are impossible are left out.
(define (bv-cases x)
  (for*/list ([v (in-range (expt 2 (bv-width x)))]
              [g (in-value (settle (bv-eq x (nat->bv v))))]
              #:when g)
    (cons v g)))

;; bv-lift : (Natural ... -> (U Natural Boolean)) (Listof BV) -> (U Formula BV)
;; Applies f to every possible combination of input values.
;; If every output is a Boolean, the result is the Formula "f returns #t".
;; If every output is a natural number, bit j of the result is the OR of the
;; formulas for the combinations whose output has bit j set.
;; f is only called on combinations that can actually occur.
(define (bv-lift f xs)
  ;; combos : (Listof (Pair (Listof Natural) Formula))
  (define combos
    (for/fold ([acc (list (cons '() #t))])
              ([x (in-list (reverse xs))])
      (for*/list ([c (in-list (bv-cases x))]
                  [a (in-list acc)]
                  [g (in-value (settle (mk-and (cdr c) (cdr a))))]
                  #:when g)
        (cons (cons (car c) (car a)) g))))
  ;; outs : (Listof (Pair (U Natural Boolean) Formula))
  (define outs
    (for/list ([c (in-list combos)])
      (cons (apply f (car c)) (cdr c))))
  (cond
    [(andmap (λ (o) (boolean? (car o))) outs)
     (for/fold ([acc #f]) ([o (in-list outs)] #:when (car o))
       (mk-or acc (cdr o)))]
    [(andmap (λ (o) (exact-nonnegative-integer? (car o))) outs)
     (define w (for/fold ([m 0]) ([o (in-list outs)]) (max m (integer-length (car o)))))
     (bv-trim
      (BV (for/list ([j (in-range w)])
            (for/fold ([acc #f]) ([o (in-list outs)] #:when (bitwise-bit-set? (car o) j))
              (mk-or acc (cdr o))))))]
    [else
     (error 'bv-lift "f must return only Booleans or only natural numbers, got ~a"
            (remove-duplicates (map car outs)))]))
