#lang racket
;; Tests for bdd.rkt: knowledge compilation and weighted model counting.
(require rackunit cryptppl/formula cryptppl/bdd)

;; # KNOWLEDGE COMPILATION

(define kc knowledge-compilation)
(define x (varF 0))
(define y (varF 1))
(define z (varF 2))

;; Constants compile to terminals
(check-eq? (kc #t) #t)
(check-eq? (kc #f) #f)

;; A single variable is one node: if x then #t else #f
(check-equal? (BddNode-v (kc x)) 0)
(check-eq? (BddNode-h (kc x)) #t)
(check-eq? (BddNode-l (kc x)) #f)

;; Negating a variable swaps the terminals
(check-eq? (BddNode-h (kc (notF x))) #f)
(check-eq? (BddNode-l (kc (notF x))) #t)

;; Compiling the same formula twice gives the same node
(check-eq? (kc (andF x y)) (kc (andF x y)))

;; Different functions give different nodes
(check-not-eq? (kc (andF x y)) (kc (orF x y)))
(check-not-eq? (kc (xorF x y)) (kc (orF x y)))

;; Contradiction and tautology collapse to terminals
(check-eq? (kc (andF x (notF x))) #f)
(check-eq? (kc (orF x (notF x))) #t)

;; Double negation
(check-eq? (kc (notF (notF x))) (kc x))

;; Idempotence
(check-eq? (kc (andF x x)) (kc x))
(check-eq? (kc (orF x x)) (kc x))

;; Commutativity
(check-eq? (kc (andF x y)) (kc (andF y x)))
(check-eq? (kc (orF x y)) (kc (orF y x)))
(check-eq? (kc (xorF x y)) (kc (xorF y x)))

;; De Morgan
(check-eq? (kc (orF x y)) (kc (notF (andF (notF x) (notF y)))))
(check-eq? (kc (andF x y)) (kc (notF (orF (notF x) (notF y)))))

;; Absorption
(check-eq? (kc (orF x (andF x y))) (kc x))
(check-eq? (kc (andF x (orF x y))) (kc x))

;; Distributivity
(check-eq? (kc (andF x (orF y z)))
           (kc (orF (andF x y) (andF x z))))

;; Reduction: y doesn't matter, so its nodes disappear
(check-eq? (kc (orF (andF x y) (andF x (notF y)))) (kc x))

;; Ordering: the smallest variable is at the root, whatever the formula's order
(check-equal? (BddNode-v (kc (andF y x))) 0)
(check-equal? (BddNode-v (BddNode-h (kc (andF y x)))) 1)

;; xor matches its definition (x ∧ ¬y) ∨ (¬x ∧ y)
(check-eq? (kc (xorF x y))
           (kc (orF (andF x (notF y)) (andF (notF x) y))))

;; xor laws: x ⊕ x = #f, x ⊕ ¬x = #t, x ⊕ #f = x, x ⊕ #t = ¬x
(check-eq? (kc (xorF x x)) #f)
(check-eq? (kc (xorF x (notF x))) #t)
(check-eq? (kc (xorF x #f)) (kc x))
(check-eq? (kc (xorF x #t)) (kc (notF x)))

;; xor cancels: (x ⊕ y) ⊕ y = x, the reason the one-time pad decrypts
(check-eq? (kc (xorF (xorF x y) y)) (kc x))

;; xor is associative
(check-eq? (kc (xorF (xorF x y) z)) (kc (xorF x (xorF y z))))

;; A shared subformula is compiled once and gives the same node in both uses
(let* ([shared (andF x y)]
       [phi (orF shared (xorF shared z))])
  (check-eq? (kc phi) (kc (orF (andF x y) z))))


;; # WEIGHTED MODEL COUNTING

;; Terminals
(check-equal? (bdd-wmc #t (hash)) 1)
(check-equal? (bdd-wmc #f (hash)) 0)

;; A single variable has its own weight
(check-equal? (bdd-wmc (kc x) (hash 0 1/3)) 1/3)
(check-equal? (bdd-wmc (kc (notF x)) (hash 0 1/3)) 2/3)

;; Independent conjunction, disjunction, and exclusive or
(check-equal? (bdd-wmc (kc (andF x y)) (hash 0 1/3 1 1/4)) 1/12)
(check-equal? (bdd-wmc (kc (orF x y)) (hash 0 1/3 1 1/4)) 1/2)
(check-equal? (bdd-wmc (kc (xorF x y)) (hash 0 1/3 1 1/4)) 5/12)

;; The same BDD gives different answers under different weights
(check-equal? (bdd-wmc (kc (andF x y)) (hash 0 1/2 1 1/2)) 1/4)

;; A skipped level: x ∧ z ignores y, so y contributes a factor of 1
(check-equal? (bdd-wmc (kc (andF x z)) (hash 0 1/2 1 1/7 2 1/3)) 1/6)
