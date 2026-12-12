#lang racket
(require memoize "formula.rkt")

;; Based on Professor Steven Holtzen's course on Programming with Probabilities
;; https://sholtzen.dev/fall26-pwp/Knowledge_Compilers.html

(provide knowledge-compilation
         bdd-wmc
         (struct-out BddNode))

;; # Knowledge Compilation

(struct BddNode (v h l))
;; A BDD is one of
;; - #t
;; - #f
;; - (BddNode Var BDD BDD)
;; Interpretation: #t and #f are nodes
;; if v then h else l
;; Invariants:
;; - Ordered: each variable is encountered in a fixed order starting from the root node
;; (variables of children nodes larger than those of parent nodes)
;; - Reduced: structurally identical BDD children are merged into a single BDD
;; - Canonical: exactly one BDD for every Boolean Function (for a particular order)

;; bdd-table : (Hash (List Var BDD BDD) BddNode)
(define bdd-table (make-hash))

;; mk-node : Var BDD BDD -> BDD
;; create a new canonical BddNode
(define (mk-node v h l)
  ;; canonicalize : BddNode -> BddNode
  ;; Returns the existing node with the same fields as bn if there is one;
  ;; otherwise set new BddNode in the bdd-table and returns it.
  (define (canonicalize bn)
    (hash-ref! bdd-table
               (list (BddNode-v bn) (BddNode-h bn) (BddNode-l bn))
               bn))
  (if (eq? h l)
      h
      (canonicalize (BddNode v h l))))

;; bdd-mk-var : Var -> BDD
;; Builds the BDD for the formula consisting of the single variable v.
(define (bdd-mk-var v)
  (mk-node v #t #f))

;; bdd-and : BDD BDD -> BDD
;; Computes the BDD for the conjunction f ∧ g.
(define/memo (bdd-and f g)
  (match (list f g)
    [(list #t x) x]
    [(list x #t) x]
    [(list _ #f) #f]
    [(list #f _) #f]
    [(list x y) #:when (eq? x y) x]
    [(list (BddNode v1 h1 l1) (BddNode v2 h2 l2))
     (if (= v1 v2)
         ; if variables are equal, recurse
         (mk-node v1 (bdd-and h1 h2) (bdd-and l1 l2))
         ; otherwise, find the first essential and recurse
         ; on that one
         (if (< v1 v2)
             (mk-node v1 (bdd-and h1 g) (bdd-and l1 g))
             (mk-node v2 (bdd-and h2 f) (bdd-and l2 f))))]))

;; bdd-or : BDD BDD -> BDD
;; Computes the BDD for the disjunction f ∨ g.
(define/memo (bdd-or f g)
  (match (list f g)
    [(list #t _) #t]
    [(list _ #t) #t]
    [(list #f x) x]
    [(list x #f) x]
    [(list x y) #:when (eq? x y) x]
    [(list (BddNode v1 h1 l1) (BddNode v2 h2 l2))
     (if (= v1 v2)
         ; if variables are equal, recurse
         (mk-node v1 (bdd-or h1 h2) (bdd-or l1 l2))
         ; otherwise, find the first essential and recurse
         ; on that one
         (if (< v1 v2)
             (mk-node v1 (bdd-or h1 g) (bdd-or l1 g))
             (mk-node v2 (bdd-or f h2) (bdd-or f l2))))]))

;; bdd-xor : BDD BDD -> BDD
;; Computes the BDD for the exclusive or f ⊕ g.
(define/memo (bdd-xor f g)
  (match (list f g)
    [(list #f x) x]
    [(list x #f) x]
    [(list #t x) (bdd-not x)]
    [(list x #t) (bdd-not x)]
    [(list x y) #:when (eq? x y) #f]
    [(list (BddNode v1 h1 l1) (BddNode v2 h2 l2))
     (if (= v1 v2)
         (mk-node v1 (bdd-xor h1 h2) (bdd-xor l1 l2))
         (if (< v1 v2)
             (mk-node v1 (bdd-xor h1 g) (bdd-xor l1 g))
             (mk-node v2 (bdd-xor h2 f) (bdd-xor l2 f))))]))

;; bdd-not : BDD -> BDD
;; Computes the BDD for the negation ¬f by swapping the terminal nodes.
(define/memo (bdd-not f)
  (match f
    [#t #f]
    [#f #t]
    [(BddNode v h l)
     (mk-node v (bdd-not h) (bdd-not l))]))

;; knowledge-compilation : Formula -> BDD
(define (knowledge-compilation phi)
  (define cache (make-hasheq))
  (define (kc phi)
    (hash-ref! cache phi
               (λ ()
                 (match phi
                   [#t #t]
                   [#f #f]
                   [(varF v)
                    (bdd-mk-var v)]
                   [(notF e)
                    (bdd-not (kc e))]
                   [(andF e1 e2)
                    (bdd-and (kc e1) (kc e2))]
                   [(orF e1 e2)
                    (bdd-or (kc e1) (kc e2))]
                   [(xorF e1 e2)
                    (bdd-xor (kc e1) (kc e2))]))))
  (kc phi))


;; # Weighted Model Counting

;; bdd-wmc : BDD WeightTable -> Number
;; BDD weighted model counting
;; Returns the probability of the BDD resulting in #t
(define (bdd-wmc bdd w)
  (define/memo (bdd-wmc-inner b)
    (match b
      [#t 1]
      [#f 0]
      [(BddNode v h l)
       (+ (* (bdd-wmc-inner h) (hash-ref w v))
          (* (bdd-wmc-inner l) (- 1 (hash-ref w v))))]))
  (bdd-wmc-inner bdd))
