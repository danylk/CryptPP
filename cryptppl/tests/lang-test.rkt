#lang racket
;; Tests for P7: the minimal #lang cryptppl.
(require rackunit
         cryptppl/pipeline
         (prefix-in cp: cryptppl/lang))

;; run : (Listof S-expression) -> String
;; Declares a #lang cryptppl module with the given body, runs it, and
;; returns everything it printed. The body is wrapped in #%module-begin
;; explicitly: otherwise Racket partially expands a module's only form
;; before cryptppl's #%module-begin sees it.
(define (run forms)
  (parameterize ([current-namespace (make-base-namespace)])
    (eval `(module m cryptppl/lang (#%module-begin ,@forms)))
    (with-output-to-string (λ () (dynamic-require ''m #f)))))

;; compile-error? : (Listof S-expression) -> Boolean
;; Whether declaring the module fails at compile time.
(define (compile-error? forms)
  (with-handlers ([exn:fail:syntax? (λ (e) #t)])
    (parameterize ([current-namespace (make-base-namespace)])
      (eval `(module m cryptppl/lang (#%module-begin ,@forms)))
      #f)))

;; prints? : String String -> Boolean
(define (prints? out needle) (string-contains? out needle))


;; # Each form expands to the right struct

(test-case "core forms"
  (check-equal? (cp:flip) (flipE 1/2))
  (check-equal? (cp:flip 1/3) (flipE 1/3))
  (check-equal? (cp:not #t) (notE #t))
  (check-equal? (cp:and (flipE 1/2) #t (flipE 1/3)) (andE (flipE 1/2) (andE #t (flipE 1/3))))
  (check-equal? (cp:or (flipE 1/2) (flipE 1/3)) (orE (flipE 1/2) (flipE 1/3)))
  (check-equal? (cp:xor #t #f) (xorE #t #f))
  (check-equal? (cp:if #t #f #t) (ifE #t #f #t))
  ;; the empty forms are their identities
  (check-equal? (cp:and) #t)
  (check-equal? (cp:or) #f)
  (check-equal? (cp:xor) #f))

(test-case "number forms"
  (check-equal? (cp:bits 3) (bitsE 3))
  (check-equal? (cp:concat (natE 1) (natE 1) 2) (concatE (natE 1) (natE 1) 2))
  (check-equal? (cp:slice (natE 13) 1 3) (sliceE (natE 13) 1 3))
  (check-equal? (cp:eq (natE 1) (natE 1)) (eqE (natE 1) (natE 1)))
  (check-equal? (cp:uniform 5) (uniformE 5))
  (check-equal? (cp:observe #t) (observeE #t)))

(test-case "let binds variables that symbolic execution shares"
  (check-equal? (compiler (cp:let ([x (flipE 1/2)]) (xorE x x))) 0)
  (check-equal? (compiler (cp:let ([a (flipE 1/2)] [b (flipE 1/2)]) (andE a b))) 1/4)
  (check-equal? (compiler (cp:let* ([a (flipE 1/2)] [b (notE a)]) (orE a b))) 1))


;; # Whole programs

(test-case "Monty Hall from homework 1, in #lang cryptppl"
  (define out
    (run '((define door1 (flip 1/3))
           (define door2 (and (not door1) (flip 1/2)))
           (define door3 (and (not door1) (not door2)))
           (pr door1 #:expect 1/3)
           (pr door1 #:given (or (and door1 (flip 1/2)) door2) #:expect 1/3)
           (pr door2 #:given (or (and door1 (flip 1/2)) door2) #:expect 2/3))))
  (check-true (prints? out "Pr[door1] = 1/3"))
  (check-true (prints? out "= 2/3")))

(test-case "the homework observe examples"
  (void (run '((define x (flip 1/2))
         (define y (flip 1/2))
         (pr x #:given (or x y) #:expect 2/3))))
  (void (run '((define x (flip 1/2))
         (define y (flip 1/3))
         (pr (and (observe x) y) #:expect 1/3)))))

(test-case "a top-level define is one value within a query"
  (void (run '((define x (flip 1/2))
         (pr (xor x x) #:expect 0)
         (pr (or x (not x)) #:expect 1)))))

(test-case "natural-number literals are constants"
  (void (run '((pr (eq 5 5) #:expect 1)
         (pr (eq 5 4) #:expect 0)
         (pr (eq (xor 5 3) 6) #:expect 1)))))

(test-case "a numeric query prints its distribution"
  (define out (run '((define k (bits 2))
                     (pr (xor k 2)))))
  (check-true (prints? out "{0: 1/4, 1: 1/4, 2: 1/4, 3: 1/4}")))

(test-case "a bare expression is a query"
  (define out (run '((flip 1/3))))
  (check-regexp-match #rx"Pr\\[\\(flip 1/3\\)\\] = 1/3" out))

(test-case "the one-time pad"
  (void (run '((define k (bits 2))
         (define c (xor k 2))
         (pr (eq c 3) #:expect 1/4)
         ;; seeing c = 3 pins down the key
         (pr (eq k 1) #:given (eq c 3) #:expect 1)))))

(test-case "concat and slice: the toy PRG s ‖ s"
  (void (run '((define s (bits 2))
         (define g (concat s s 2))
         (pr (eq (slice g 0 2) (slice g 2 4)) #:expect 1)))))

(test-case "local let, and rejection sampling with observe"
  (void (run '((pr (let ([a (flip 1/2)] [b (flip 1/2)]) (and a b)) #:expect 1/4)
         (pr (let* ([u (bits 2)] [o (observe (not (eq u 3)))]) (eq u 0)) #:expect 1/3)))))

(test-case "lift applies Racket functions"
  (void (run '((pr (lift (λ (v) (< v 3)) (uniform 10)) #:expect 3/10)
         (pr (eq (lift (λ (v) (modulo (* 3 v) 7)) (uniform 7)) 0) #:expect 1/7)))))

(test-case "functions for reusable pieces"
  (void (run '((define (enc m key) (xor m key))
               (define k (bits 2))
               (pr (eq (enc 1 k) (xor k 1)) #:expect 1)))))

(test-case "#:expect fails loudly when the number is wrong"
  (check-exn #rx"pr" (λ () (run '((pr (flip 1/3) #:expect 1/2)))))
  (check-exn #rx"pr" (λ () (run '((pr (bits 2) #:expect 1/2))))))


;; # Compile-time errors

(test-case "mistakes are caught when the module is compiled"
  ;; an unbound variable
  (check-true (compile-error? '((pr y))))
  ;; a name that is not a CryptPPL form
  (check-true (compile-error? '((pr (foo 1)))))
  ;; probabilities must be exact and in [0, 1]
  (check-true (compile-error? '((pr (flip 2)))))
  (check-true (compile-error? '((pr (flip 0.5)))))
  ;; fractions are not CryptPPL values
  (check-true (compile-error? '((pr (eq 1/2 0)))))
  ;; define only at the top level
  (check-true (compile-error? '((pr (let ([x (define y (flip))]) x)))))
  ;; slice bounds in order
  (check-true (compile-error? '((pr (eq (slice 13 3 1) 0)))))
  ;; a correct module is not an error
  (check-false (compile-error? '((define x (flip 1/2)) (pr x)))))


;; # Functions

(test-case "each call of a function is fresh randomness"
  (void (run '((define (fresh-key) (bits 2))
               (pr (eq (fresh-key) (fresh-key)) #:expect 1/4)))))

(test-case "a function's argument is evaluated once per call"
  (void (run '((define (same? r) (eq r r))
               (pr (same? (bits 4)) #:expect 1)))))

(test-case "functions can call each other and use top-level defines"
  (void (run '((define (g x) (and x (h x)))
               (define (h y) (not y))
               (pr (g (flip)) #:expect 0)
               (define k (bits 2))
               (define (enc m) (xor m k))
               (pr (eq (enc 1) (xor k 1)) #:expect 1)))))

(test-case "define-syntax-rule is not part of the language"
  (check-true (compile-error? '((define-syntax-rule (not-b) #f) (pr (not-b))))))

(test-case "function mistakes are compile-time errors"
  ;; wrong number of arguments
  (check-true (compile-error? '((define (f x) x) (pr (f)))))
  ;; a function used without being called
  (check-true (compile-error? '((define (f x) x) (pr (eq f 1)))))
  ;; recursion, direct and mutual
  (check-true (compile-error? '((define (f x) (f x)) (pr (f #t)))))
  (check-true (compile-error? '((define (f x) (g x)) (define (g x) (f x)) (pr (f #t)))))
  ;; duplicate parameter names
  (check-true (compile-error? '((define (f x x) x) (pr (f #t #t))))))


;; # Racket helpers

(test-case "racket helpers are visible inside lift"
  (void (run '((racket (define (square v) (modulo (* v v) 7)))
               ;; v² = 1 for v = 1, 6
               (pr (eq (lift square (uniform 7)) 1) #:expect 2/7)
               ;; v² = 2 for v = 3, 4
               (pr (lift (λ (v) (= (square v) 2)) (uniform 7)) #:expect 2/7)))))

(test-case "racket helpers are not CryptPPL forms"
  (check-true (compile-error? '((racket (define (square v) v)) (pr (eq (square 1) 1))))))


;; # Advantages, bounds and sources (Boneh–Shoup attack games)

(test-case "adv: |Pr[W0] − Pr[W1]| over Experiment 0 and Experiment 1"
  (define out
    (run '((define (E k m) (xor k m))
           (define (challenger b) (let ([k (bits 2)]) (E k (if (eq b 1) 3 0))))
           (define (A c) (eq (slice c 0 1) 1))
           ;; the one-time pad hides the low bit; the identity cipher does not
           (adv (A (challenger 0)) (A (challenger 1)) #:expect 0)
           (adv (A 0) (A 3) #:expect 1))))
  (check-true (prints? out "|Pr[(A (challenger 0))] − Pr[(A (challenger 1))]| = 0")))

(test-case "#:name prints the advantage under the book's name"
  (check-true (prints? (run '((adv (flip 1/2) (flip 1/4) #:name "SSadv[A, E]")))
                       "SSadv[A, E] = 1/4"))
  (check-true (prints? (run '((pr (flip 1/3) #:name "Pr[W0]"))) "Pr[W0] = 1/3"))
  ;; a named numeric query prints its distribution under the name
  (check-true (prints? (run '((pr (bits 1) #:name "c"))) "c: {0: 1/2, 1: 1/2}")))

(test-case "an equality theorem: the stream cipher, SSadv = 2 · PRGadv (Thm 3.1)"
  (define out
    (run '((define (G s) (concat s s 2))
           (define (A c) (not (eq (slice c 0 2) (slice c 2 4))))
           (define (prg-challenger b) (if (eq b 1) (bits 4) (G (bits 2))))
           (define (B r) (let ([b (flip)]) (eq (A (xor r (if b 1 0))) b)))
           (adv (B (prg-challenger 0)) (B (prg-challenger 1)) #:as prg-adv #:expect 1/2)
           (define (challenger b) (let ([s (bits 2)]) (xor (G s) (if (eq b 1) 1 0))))
           (adv (A (challenger 0)) (A (challenger 1)) #:name "SSadv[A, E]"
                #:expect (* 2 prg-adv) #:at-most (* 2 prg-adv) #:source "Thm 3.1"))))
  (check-true (prints? out "SSadv[A, E] = 1 ≤ 1  ✓  (Thm 3.1)")))

(test-case "#:expect takes an expression over numbers and earlier #:as names"
  (void (run '((pr (flip 1/3) #:as p)
               (pr (flip 2/3) #:expect (* 2 p))
               (pr (flip 1/4) #:expect (+ 1/8 1/8)))))
  (check-exn #rx"expected 2/3" (λ () (run '((pr (flip 1/3) #:as p)
                                            (pr (flip 1/2) #:expect (* 2 p)))))))

(test-case "#:as and #:at-most on pr"
  (void (run '((pr (flip 1/3) #:as p)
               (pr (flip 1/4) #:at-most p)
               (pr (flip 1/3) #:at-most (* 2 1/6) #:source "equal is fine")))))

(test-case "a violated bound fails loudly"
  (check-exn #rx"exceeds" (λ () (run '((pr (flip 1/2) #:at-most 1/4)))))
  (check-exn #rx"exceeds" (λ () (run '((adv #t #f #:at-most 1/2))))))


;; # Random functions and permutations

(test-case "a random function is consistent and uniform"
  (void (run '((define f (random-function 2 2))
               ;; the same input always gives the same output
               (pr (eq (f 1) (f 1)) #:expect 1)
               ;; distinct inputs give independent outputs
               (pr (eq (f 0) (f 1)) #:expect 1/4)
               ;; a random input collides with input 0 when equal, or by chance
               (define x (bits 2))
               (pr (eq (f x) (f 0)) #:expect 7/16))))
  (check-true (prints? (run '((define f (random-function 2 2)) (pr (f 3))))
                       "{0: 1/4, 1: 1/4, 2: 1/4, 3: 1/4}")))

(test-case "a random permutation never collides on distinct inputs"
  (void (run '((define P (random-permutation 2))
               (pr (eq (P 0) (P 1)) #:expect 0)
               (pr (eq (P 2) (P 2)) #:expect 1)
               ;; Pr[P(0) = 0 and P(1) = 1] = 1/4 · 1/3
               (pr (and (eq (P 0) 0) (eq (P 1) 1)) #:expect 1/12))))
  (check-true (prints? (run '((define P (random-permutation 2)) (pr (P 1))))
                       "{0: 1/4, 1: 1/4, 2: 1/4, 3: 1/4}")))

(test-case "random-function mistakes are compile-time errors"
  ;; only inside a top-level define
  (check-true (compile-error? '((pr (eq ((random-function 2 2) 0) 0)))))
  ;; one argument
  (check-true (compile-error? '((define f (random-function 2 2)) (pr (eq (f 0 1) 0)))))
  ;; it must be called
  (check-true (compile-error? '((define f (random-function 2 2)) (pr (eq f 0))))))


;; # The best possible adversary: Δ[P0, P1]

(test-case "best-adv: the one-time pad hides everything, the identity cipher nothing"
  (void (run '((define (challenger b) (let ([k (bits 2)]) (xor k (if (eq b 1) 3 0))))
               (best-adv (challenger 0) (challenger 1) #:expect 0)
               (best-adv 0 3 #:expect 1)))))

(test-case "best-adv: the halves test is the best distinguisher for s ‖ s"
  (void (run '((define (challenger b) (if (eq b 1) (bits 4) (let ([s (bits 2)]) (concat s s 2))))
               (define (A r) (eq (slice r 0 2) (slice r 2 4)))
               (adv (A (challenger 0)) (A (challenger 1)) #:as ours)
               (best-adv (challenger 0) (challenger 1) #:expect ours #:at-most ours)))))

(test-case "best-adv: random permutation against random function (Attack Game 4.3)"
  (void (run '((define f (random-function 2 2))
               (define P (random-permutation 2))
               ;; Q = 2: the best adversary is the collision test
               (best-adv (concat (P 1) (P 0) 2) (concat (f 1) (f 0) 2) #:expect 1/4)
               ;; Q = 3
               (best-adv (concat (P 2) (concat (P 1) (P 0) 2) 4)
                         (concat (f 2) (concat (f 1) (f 0) 2) 4)
                         #:expect 5/8)))))

(test-case "best-adv prints Δ, or its #:name"
  (check-true (prints? (run '((best-adv #t #f))) "Δ[#t, #f] = 1"))
  (check-true (prints? (run '((best-adv (bits 1) (bits 1) #:name "max_A SSadv[A, E] = Δ[P0, P1]")))
                       "max_A SSadv[A, E] = Δ[P0, P1] = 0")))


;; # Libraries in racket blocks

(test-case "a library required in a racket block is visible inside lift"
  (void (run '((racket (require racket/list))
               (pr (lift (λ (v) (= (first (list v)) 1)) (uniform 2)) #:expect 1/2)))))

(test-case "cryptppl/protocols from a racket block"
  (void (run '((racket (require cryptppl/protocols)
                       (define ((agree as bs) r) (= (poly-mod as r 7) (poly-mod bs r 7))))
               (pr (lift (agree '(1 2) '(1 3)) (uniform 7)) #:expect 1/7)))))


;; # Adaptive queries to a random function

(test-case "a query can depend on an earlier answer"
  (void (run '((define f (random-function 2 2))
               ;; the same adaptive query twice gives the same answer
               (pr (eq (f (f 0)) (f (f 0))) #:expect 1)
               ;; f(f(0)) = f(0): certain when f(0) = 0, else 1/4
               (pr (eq (f (f 0)) (f 0)) #:expect 7/16)))))


;; # Sequences of games (Boneh–Shoup: Game 0, Game 1, ..., events Wj)

(test-case "games: Pr[Wj] for each game, and each step with what changed"
  (define out
    (run '((games [(flip 1/3) "the attack game"]
                  [(flip 1/2) "first change"]
                  [(flip 1/4) "second change"]
                  #:expect (1/3 1/2 1/4)))))
  (check-true (prints? out "Game 0   Pr[W0] = 1/3"))
  (check-true (prints? out "the attack game"))
  (check-true (prints? out "|Pr[W1] − Pr[W0]| = 1/6"))
  (check-true (prints? out "first change"))
  (check-true (prints? out "|Pr[W0] − Pr[W2]| = 1/12 ≤ Σ = 5/12  ✓")))

(test-case "games: descriptions are optional"
  (check-true (prints? (run '((games [(flip 1/2)] [(flip 1/4)]))) "Game 1   Pr[W1] = 1/4")))

(test-case "games: each game is its own experiment over the defines"
  (void (run '((define x (flip 1/2))
               (games [x] [(not x)] #:expect (1/2 1/2))))))

(test-case "games: the bit-guessing proof of Thm 3.1 ends at Pr[W1] = 1/2"
  (void (run '((define (A c) (not (eq (slice c 0 2) (slice c 2 4))))
               (define (game0) (let ([b (flip)] [s (bits 2)]) (eq (A (xor (concat s s 2) (if b 1 0))) b)))
               (define (game1) (let ([b (flip)] [r (bits 4)]) (eq (A (xor r (if b 1 0))) b)))
               (games [(game0)] [(game1) "r ← G(s) replaced by r ←R R"] #:as adv* #:expect (1 1/2))
               (pr (flip 1/2) #:expect adv*)))))

(test-case "games: #:as names |Pr[W0] − Pr[Wn]|"
  (void (run '((games [#t] [(flip 1/4)] #:as a)
               ;; a = |1 − 1/4| = 3/4, so this bound holds and the next one fails
               (pr (flip 3/4) #:at-most a))))
  (check-exn #rx"exceeds" (λ () (run '((games [#t] [(flip 1/4)] #:as a)
                                       (pr (flip 4/5) #:at-most a))))))

(test-case "games: a single game has no steps"
  (check-true (prints? (run '((games [(flip 1/3)]))) "|Pr[W0] − Pr[W0]| = 0 ≤ Σ = 0")))

(test-case "games: a wrong #:expect fails loudly"
  (check-exn #rx"games" (λ () (run '((games [#t] [#f] #:expect (1 1)))))))

(test-case "games: mistakes are compile-time errors"
  ;; no games at all
  (check-true (compile-error? '((games))))
  ;; a game outside brackets
  (check-true (compile-error? '((games (flip 1/2)))))
  ;; only at the top level
  (check-true (compile-error? '((pr (games [#t]))))))


;; # The Difference Lemma (Boneh–Shoup Thm 4.7)

(test-case "difference-lemma: W0 ∧ ¬Z ⇔ W1 ∧ ¬Z, and |Pr[W0] − Pr[W1]| ≤ Pr[Z]"
  (define out
    (run '((define x (flip 1/2))
           (define z (flip 1/4))
           (difference-lemma x (if z #t x) #:Z z #:expect 1/8))))
  (check-true (prints? out "= 1/8  (≈ 0.125) ≤ Pr[Z] = 1/4  ✓")))

(test-case "difference-lemma: an input collision as Z (the forgetful gnome)"
  (void (run '((define x1 (bits 2))
               (define x2 (bits 2))
               (define y1 (bits 2))
               (define y2 (bits 2))
               ;; Game 2 answers a repeated input consistently, Game 3 does not
               (difference-lemma (eq y1 (if (eq x1 x2) y1 y2)) (eq y1 y2)
                                 #:Z (eq x1 x2) #:name "|Pr[W2] − Pr[W3]|" #:expect 3/16)))))

(test-case "difference-lemma: events that differ without Z are rejected"
  (check-exn #rx"differ with probability"
             (λ () (run '((define x (flip 1/2))
                          (define z (flip 1/4))
                          (difference-lemma x (not x) #:Z z))))))

(test-case "difference-lemma: #:as names the difference"
  (void (run '((define z (flip 1/4))
               (difference-lemma #f z #:Z z #:as d)
               (pr (flip 1/4) #:at-most d)))))


;; # Malformed queries get a clear message

(test-case "a query with bad options names the form and its options"
  (for ([forms '(((pr (flip 1/2) #:expect))
                 ((adv (flip 1/2)))
                 ((adv (flip 1/2) #:bit (flip)))
                 ((best-adv (flip 1/2)))
                 ((games [#t] #:expect 1))
                 ((difference-lemma #t #f)))])
    (check-exn #rx"expected \\(" (λ () (run forms)) (~a forms))))
