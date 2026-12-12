#lang racket
;; Tests for formula.rkt: the smart constructors on their own.
(require rackunit cryptppl/formula)

(define x (varF 0))
(define y (varF 1))

;; # mk-not

;; Constants negate
(check-equal? (mk-not #t) #f)
(check-equal? (mk-not #f) #t)

;; A non-constant gets a notF node
(check-equal? (mk-not x) (notF x))

;; Double negation returns the original object
(check-eq? (mk-not (mk-not x)) x)
(check-eq? (mk-not (notF y)) y)

;; # mk-and

;; #f absorbs on either side, even against #t
(check-equal? (mk-and #f x) #f)
(check-equal? (mk-and x #f) #f)
(check-equal? (mk-and #f #t) #f)
(check-equal? (mk-and #t #f) #f)

;; #t is the identity, and the other argument comes back unchanged
(check-eq? (mk-and #t x) x)
(check-eq? (mk-and x #t) x)
(check-equal? (mk-and #t #t) #t)

;; The same object: x ∧ x = x
(check-eq? (mk-and x x) x)

;; Otherwise a node is built, in argument order
(check-equal? (mk-and x y) (andF x y))
(check-equal? (mk-and y x) (andF y x))

;; eq?, not equal?: two separately built (varF 0) are not merged
(check-equal? (mk-and (varF 0) (varF 0)) (andF (varF 0) (varF 0)))

;; # mk-or

;; #t absorbs on either side, even against #f
(check-equal? (mk-or #t x) #t)
(check-equal? (mk-or x #t) #t)
(check-equal? (mk-or #t #f) #t)
(check-equal? (mk-or #f #t) #t)

;; #f is the identity
(check-eq? (mk-or #f x) x)
(check-eq? (mk-or x #f) x)
(check-equal? (mk-or #f #f) #f)

;; x ∨ x = x
(check-eq? (mk-or x x) x)

;; Otherwise a node is built
(check-equal? (mk-or x y) (orF x y))

;; # mk-xor

;; #f is the identity
(check-eq? (mk-xor #f x) x)
(check-eq? (mk-xor x #f) x)
(check-equal? (mk-xor #f #f) #f)

;; #t negates, through mk-not
(check-equal? (mk-xor #t x) (notF x))
(check-equal? (mk-xor x #t) (notF x))
(check-eq? (mk-xor #t (notF y)) y)
(check-equal? (mk-xor #t #t) #f)
(check-equal? (mk-xor #t #f) #t)

;; x ⊕ x = #f
(check-equal? (mk-xor x x) #f)

;; Otherwise a node is built
(check-equal? (mk-xor x y) (xorF x y))

;; # Combinations used by the bit-vector code

;; Equality of a bit with a constant: ¬(x ⊕ #t) = x and ¬(x ⊕ #f) = ¬x
(check-eq? (mk-not (mk-xor x #t)) x)
(check-equal? (mk-not (mk-xor x #f)) (notF x))

;; Equality of two constant bits folds to a terminal
(check-equal? (mk-not (mk-xor #t #t)) #t)
(check-equal? (mk-not (mk-xor #t #f)) #f)

;; A one-bit full adder on constants folds completely: 1 + 1 + 0 = 0 carry 1
(let* ([a #t] [b #t] [cin #f]
       [axb (mk-xor a b)]
       [s (mk-xor axb cin)]
       [cout (mk-or (mk-and a b) (mk-and cin axb))])
  (check-equal? s #f)
  (check-equal? cout #t))


;; # mk-ite (if c then t else e)

(let ([z (varF 2)])
  ;; a constant condition picks a branch, returning the same object
  (check-eq? (mk-ite #t x y) x)
  (check-eq? (mk-ite #f x y) y)
  ;; if c then #t else #f is c; if c then #f else #t is ¬c
  (check-eq? (mk-ite x #t #f) x)
  (check-equal? (mk-ite x #f #t) (notF x))
  ;; a constant branch folds away
  (check-equal? (mk-ite x y #f) (andF x y))
  (check-equal? (mk-ite x #t y) (orF x (andF (notF x) y)))
  ;; the general case
  (check-equal? (mk-ite x y z) (orF (andF x y) (andF (notF x) z))))
