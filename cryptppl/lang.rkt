#lang racket/base

;; The surface language, #lang cryptppl: the one interface for writing
;; schemes, games, adversaries, reductions and protocols.
;; Every CryptPPL form is a macro that expands to the structs from
;; syntax.rkt, so a program written here means exactly what the same
;; program built from structs means. Plain Racket is used only for
;; arithmetic on concrete values, in racket blocks (e.g. cryptppl/protocols).
;;
;; Top level
;;   (define x e)                  a random value, shared within each query
;;   (define (f x ...) body)       a function; each call is inlined, its
;;                                 arguments are evaluated once, and any
;;                                 randomness in body is fresh per call
;;   (define f (random-function in out))   a random function from in-bit to
;;                                 out-bit strings, shared within each query
;;   (define f (random-permutation n))     a random permutation of n-bit strings
;;   (racket form ...)             racket/base helpers, visible inside lift;
;;                                 a (require m) in the block makes m's
;;                                 names visible inside lift too
;;   e  or  (pr e option ...)      print Pr[e] (or the distribution of e)
;;
;; Queries follow Boneh–Shoup's attack games. An attack game has two
;; experiments; Wb is the event that the adversary outputs 1 in Experiment b.
;;   (adv w0 w1 option ...)        the advantage |Pr[W0] − Pr[W1]|
;;   (best-adv v0 v1 option ...)   the statistical distance Δ[P0, P1] of the
;;                                 adversary's views in the two experiments:
;;                                 the best advantage of ANY adversary that
;;                                 sees them (Thm 3.10)
;;   (games [e "game"] [e "change"] ... option ...)
;;                                 a sequence of games, Game 0, Game 1, ...;
;;                                 e is the event Wj in Game j. Prints Pr[Wj]
;;                                 and |Pr[Wj] − Pr[Wj−1]| with what changed
;;                                 (each description is optional),
;;                                 and checks |Pr[W0] − Pr[Wn]| ≤ Σ steps
;;   (difference-lemma w0 w1 #:Z z option ...)
;;                                 the Difference Lemma (Thm 4.7): checks the
;;                                 hypothesis W0 ∧ ¬Z ⇔ W1 ∧ ¬Z, and that
;;                                 |Pr[W0] − Pr[W1]| ≤ Pr[Z]. w0, w1 and z
;;                                 share randomness through top-level defines
;;   options (games takes #:expect (Pr[W0] Pr[W1] ...), #:as and #:source):
;;             #:given c           condition on c (pr only)
;;             #:expect v          fail unless the result is exactly v
;;             #:at-most bound     fail unless the result is ≤ bound
;;             #:as name           name the result, for later options
;;             #:name "text"       print the result as text, e.g. "SSadv[A, E]"
;;             #:source "text"     print where the claim comes from
;;   v and bound are Racket arithmetic over numbers and earlier #:as names.
;;
;; Expressions
;;   #t #f, natural-number literals, (flip), (flip p), (not e),
;;   (and e ...), (or e ...), (xor e ...), (if c t e),
;;   (let ([x e] ...) body), (let* ([x e] ...) body),
;;   (bits n), (concat hi lo w), (slice e lo hi), (eq a b),
;;   (uniform p), (observe c), (lift f e ...), (f e ...) for a function f,
;;   (f x) for a random function or permutation f.
;; f in lift is racket/base code and may use the racket block's helpers.

(require (for-syntax racket/base racket/list racket/string syntax/parse
                     syntax/transformer)
         racket/format
         racket/list
         racket/string
         "pipeline.rkt")

(provide (rename-out [cp-module-begin    #%module-begin]
                     [cp-top-interaction #%top-interaction]
                     [cp-datum           #%datum]
                     [cp-app             #%app]
                     [cp-top             #%top]
                     [cp-define          define]
                     [cp-flip            flip]
                     [cp-not             not]
                     [cp-and             and]
                     [cp-or              or]
                     [cp-xor             xor]
                     [cp-if              if]
                     [cp-let             let]
                     [cp-let*            let*]
                     [cp-bits            bits]
                     [cp-concat          concat]
                     [cp-slice           slice]
                     [cp-eq              eq]
                     [cp-uniform         uniform]
                     [cp-observe         observe]
                     [cp-lift            lift]
                     [cp-racket          racket]
                     [cp-random-function random-function]
                     [cp-random-permutation random-permutation])
         pr
         adv
         best-adv
         games
         difference-lemma
         require)


;; # Expressions

;; Fresh, interned names for letE, so that hygienically distinct identifiers
;; never collide in symbolic execution's environment.
(begin-for-syntax
  (define counter 0)
  (define (fresh-name id)
    (set! counter (add1 counter))
    (string->symbol (format "~a~~~a" (syntax-e id) counter))))

;; (flip) is a fair coin; (flip p) is #t with probability p, a literal in [0, 1]
(define-syntax (cp-flip stx)
  (syntax-parse stx
    [(_) #'(flipE 1/2)]
    [(_ p:number)
     #:fail-unless (let ([v (syntax-e #'p)]) (and (real? v) (exact? v) (<= 0 v 1)))
                   "probability must be an exact number between 0 and 1"
     #'(flipE 'p)]))

(define-syntax (cp-not stx)
  (syntax-parse stx
    [(_ e:expr) #'(notE e)]))

(define-syntax (cp-and stx)
  (syntax-parse stx
    [(_) #'#t]
    [(_ e:expr) #'e]
    [(_ e0:expr e:expr ...+) #'(andE e0 (cp-and e ...))]))

(define-syntax (cp-or stx)
  (syntax-parse stx
    [(_) #'#f]
    [(_ e:expr) #'e]
    [(_ e0:expr e:expr ...+) #'(orE e0 (cp-or e ...))]))

;; xor is Boolean on Booleans and bitwise on numbers
(define-syntax (cp-xor stx)
  (syntax-parse stx
    [(_) #'#f]
    [(_ e:expr) #'e]
    [(_ e0:expr e:expr ...+) #'(xorE e0 (cp-xor e ...))]))

(define-syntax (cp-if stx)
  (syntax-parse stx
    [(_ c:expr t:expr e:expr) #'(ifE c t e)]))

;; Parallel let. Each x becomes an identifier macro for (varE <fresh name>),
;; so an unbound variable is a compile-time error.
(define-syntax (cp-let stx)
  (syntax-parse stx
    [(_ ([x:id rhs:expr] ...) body:expr)
     #:fail-when (check-duplicate-identifier (syntax->list #'(x ...)))
                 "duplicate variable name in let"
     #:with (s ...) (datum->syntax #f (map fresh-name (syntax->list #'(x ...))))
     (foldr (λ (s rhs acc) #`(letE '#,s #,rhs #,acc))
            #'(let-syntax ([x (make-variable-like-transformer
                               (quote-syntax (varE 's)))] ...)
                body)
            (syntax->list #'(s ...))
            (syntax->list #'(rhs ...)))]))

;; Sequential let
(define-syntax (cp-let* stx)
  (syntax-parse stx
    [(_ () body:expr) #'body]
    [(_ (b0 b ...) body:expr) #'(cp-let (b0) (cp-let* (b ...) body))]))

(define-syntax (cp-bits stx)
  (syntax-parse stx
    [(_ n:nat) #'(bitsE 'n)]))

(define-syntax (cp-concat stx)
  (syntax-parse stx
    [(_ hi:expr lo:expr w:nat) #'(concatE hi lo 'w)]))

(define-syntax (cp-slice stx)
  (syntax-parse stx
    [(_ e:expr lo:nat hi:nat)
     #:fail-unless (<= (syntax-e #'lo) (syntax-e #'hi)) "need lo ≤ hi"
     #'(sliceE e 'lo 'hi)]))

(define-syntax (cp-eq stx)
  (syntax-parse stx
    [(_ a:expr b:expr) #'(eqE a b)]))

(define-syntax (cp-uniform stx)
  (syntax-parse stx
    [(_ p:exact-positive-integer) #'(uniformE 'p)]))

(define-syntax (cp-observe stx)
  (syntax-parse stx
    [(_ c:expr) #'(observeE c)]))

;; (lift f e ...): f is racket/base code, and it sees the helpers from the
;; module's racket blocks (the cryptppl-helpers submodule).
(define-syntax (cp-lift stx)
  (syntax-parse stx
    [(_ f e:expr ...)
     #:with racket-f (datum->syntax #'here (syntax->datum #'f) #'f)
     #:with helpers (datum->syntax #'here '(submod "." cryptppl-helpers))
     #'(liftE (let () (local-require helpers) racket-f) (list e ...))]))

;; Literals: Booleans, and natural numbers as constants
(define-syntax (cp-datum stx)
  (syntax-parse stx
    [(_ . b:boolean) #'(quote b)]
    [(_ . n:nat) #'(natE 'n)]
    [(_ . d)
     (raise-syntax-error #f "not a CryptPPL expression (only #t, #f and natural numbers)" #'d)]))

(define-syntax (cp-app stx)
  (syntax-parse stx
    [(_ f . _)
     (raise-syntax-error
      #f
      (format "`~s` is not a CryptPPL form or function (racket helpers are only usable inside lift)"
              (syntax->datum #'f))
      stx)]))

(define-syntax (cp-top stx)
  (syntax-parse stx
    [(_ . x:id) (raise-syntax-error #f "unbound variable" #'x)]))

;; these are handled by #%module-begin
(define-syntax (cp-define stx)
  (raise-syntax-error #f "only allowed at the top level of a #lang cryptppl module" stx))
(define-syntax (pr stx)
  (raise-syntax-error #f "only allowed at the top level of a #lang cryptppl module" stx))
(define-syntax (adv stx)
  (raise-syntax-error #f "only allowed at the top level of a #lang cryptppl module" stx))
(define-syntax (cp-racket stx)
  (raise-syntax-error #f "only allowed at the top level of a #lang cryptppl module" stx))
(define-syntax (best-adv stx)
  (raise-syntax-error #f "only allowed at the top level of a #lang cryptppl module" stx))
(define-syntax (games stx)
  (raise-syntax-error #f "only allowed at the top level of a #lang cryptppl module" stx))
(define-syntax (difference-lemma stx)
  (raise-syntax-error #f "only allowed at the top level of a #lang cryptppl module" stx))
(define-syntax (cp-random-function stx)
  (raise-syntax-error #f "only allowed as (define f (random-function in out)) at the top level" stx))
(define-syntax (cp-random-permutation stx)
  (raise-syntax-error #f "only allowed as (define f (random-permutation n)) at the top level" stx))


;; # Functions

(begin-for-syntax
  ;; make-function : Symbol Syntax Syntax -> (Syntax -> Syntax)
  ;; The transformer for a CryptPPL function: (f a ...) becomes
  ;; (let ([x a] ...) body), checked for arity.
  (define (make-function name params body)
    (define n (length (syntax->list params)))
    (λ (stx)
      (syntax-parse stx
        [(_ a:expr ...)
         #:fail-unless (= (length (syntax->list #'(a ...))) n)
                       (format "~a expects ~a argument(s)" name n)
                       (with-syntax ([(x ...) params] [body body])
                         #'(cp-let ([x a] ...) body))]
        [_:id (raise-syntax-error name "a function must be called, as (f arg ...)" stx)])))

  ;; check-no-recursion : (Listof (List Identifier Syntax)) -> Void
  ;; Inlining never stops for a recursive function, so reject any cycle.
  (define (check-no-recursion fns)
    (define names (map (λ (f) (syntax-e (first f))) fns))
    (define (calls body)
      (let walk ([d (syntax->datum body)])
        (cond [(pair? d) (append (walk (car d)) (walk (cdr d)))]
              [(and (symbol? d) (memq d names)) (list d)]
              [else '()])))
    (define graph (for/hash ([f (in-list fns)])
                    (values (syntax-e (first f)) (remove-duplicates (calls (second f))))))
    (for ([f (in-list fns)])
      (let visit ([n (syntax-e (first f))] [path '()])
        (when (memq n path)
          (raise-syntax-error
           'define
           (format "recursive functions are not supported: ~a"
                   (string-join (map symbol->string (reverse (cons n path))) " → "))
           (first f)))
        (for ([m (in-list (hash-ref graph n '()))])
          (visit m (cons n path)))))))


;; # Random functions and permutations
;; A random function from in-bit inputs is sampled eagerly, as a table of
;; 2^in fresh out-bit entries (one top-level random value), which has the
;; same distribution as lazy sampling. (f x) looks x up in the table, so
;; repeated inputs always agree. A random permutation is a table whose
;; entries are conditioned (observe) on being distinct.

(begin-for-syntax
  ;; table-entry : Identifier Natural Natural -> Syntax, entry i of width w
  (define (table-entry T i w)
    #`(cp-slice #,T #,(* i w) #,(* (+ i 1) w)))

  ;; make-table-function : Symbol Identifier Natural Natural -> (Syntax -> Syntax)
  ;; (f x) becomes a chain of ifs over the 2^in possible inputs.
  (define (make-table-function name T in out)
    (define N (expt 2 in))
    (λ (stx)
      (syntax-parse stx
        [(_ x:expr)
         (with-syntax ([(xv) (generate-temporaries '(input))])
           (define chain
             (for/fold ([acc (table-entry T (- N 1) out)])
                       ([i (in-range (- N 2) -1 -1)])
               #`(cp-if (cp-eq xv (natE '#,i)) #,(table-entry T i out) #,acc)))
           #`(cp-let ([xv (cp-slice x 0 #,in)]) #,chain))]
        [(_ . _) (raise-syntax-error name "a random function takes exactly one argument" stx)]
        [_:id (raise-syntax-error name "a random function must be called, as (f x)" stx)])))

  ;; permutation-table : Natural -> Syntax
  ;; 2^n fresh n-bit entries, observed to be pairwise distinct.
  (define (permutation-table n)
    (define N (expt 2 n))
    (with-syntax ([(t o) (generate-temporaries '(table distinct))])
      (define distinct
        (for*/list ([i (in-range N)] [j (in-range (+ i 1) N)])
          #`(cp-not (cp-eq #,(table-entry #'t i n) #,(table-entry #'t j n)))))
      #`(cp-let ([t (cp-bits #,(* n N))])
          (cp-let ([o (cp-observe (cp-and #,@distinct))]) t)))))


;; # Module level
;; A top-level (define x e) becomes a module-level identifier macro for
;; (varE <fresh name>), so x can be used anywhere, including inside
;; functions and define-syntax-rule macros. Each query is its own program,
;; wrapped in a letE for every define before it, so every use of x inside
;; one query is the same random value.

(begin-for-syntax
  ;; wrap : (Listof (Pair Symbol Syntax)) Syntax -> Syntax, most recent first
  (define (wrap defs body)
    (for/fold ([b body]) ([d (in-list defs)])
      #`(letE '#,(car d) #,(cdr d) #,b)))

  ;; racket-expr : Syntax -> Syntax
  ;; A bound or #:as name, in lang.rkt's racket/base context, so bounds can
  ;; use Racket arithmetic, fractions and earlier #:as names.
  (define (racket-expr stx) (datum->syntax #'here (syntax->datum stx) stx))

  ;; finish : (U Syntax #f) Syntax -> Syntax
  ;; With #:as, define the result; without it, discard the returned value.
  (define (finish as call)
    (if as
        #`(define #,(racket-expr as) #,call)
        #`(void #,call)))

  (define (opt stx) (if stx (racket-expr stx) #'#f)))

(define-syntax (cp-module-begin stx)
  (syntax-parse stx
    [(_ form ...)
     (define forms (syntax->list #'(form ...)))
     ;; pass 1: functions, for the recursion check
     (define fns
       (for/list ([f (in-list forms)]
                  #:when (syntax-parse f
                           #:literals (cp-define)
                           [(cp-define (name:id x:id ...) body:expr) #t]
                           [_ #f]))
         (syntax-parse f
           #:literals (cp-define)
           [(cp-define (name:id x:id ...) body:expr) (list #'name #'body)])))
     (check-no-recursion fns)
     ;; pass 2: everything, in order
     (define-values (decls out defs)
       (for/fold ([decls '()] [out '()] [defs '()])
                 ([f (in-list forms)])
         (syntax-parse f
           #:literals (cp-define pr adv best-adv games difference-lemma cp-racket require
                       cp-random-function cp-random-permutation)
           [(cp-define f:id (cp-random-function in-bits:nat out-bits:nat))
            (define T (car (generate-temporaries '(table))))
            (define s (fresh-name #'f))
            (define-values (in-n out-n) (values (syntax-e #'in-bits) (syntax-e #'out-bits)))
            (values (list* #`(define-syntax f
                               (make-table-function 'f (quote-syntax #,T) '#,in-n '#,out-n))
                           #`(define-syntax #,T (make-variable-like-transformer
                                                 (quote-syntax (varE '#,s))))
                           decls)
                    out
                    (cons (cons s #`(cp-bits #,(* out-n (expt 2 in-n)))) defs))]
           [(cp-define f:id (cp-random-permutation n:nat))
            (define T (car (generate-temporaries '(table))))
            (define s (fresh-name #'f))
            (define n-n (syntax-e #'n))
            (values (list* #`(define-syntax f
                               (make-table-function 'f (quote-syntax #,T) '#,n-n '#,n-n))
                           #`(define-syntax #,T (make-variable-like-transformer
                                                 (quote-syntax (varE '#,s))))
                           decls)
                    out
                    (cons (cons s (permutation-table n-n)) defs))]
           [(cp-define (name:id x:id ...) body:expr)
            #:fail-when (check-duplicate-identifier (syntax->list #'(x ...)))
                        "duplicate parameter name"
            (values (cons #'(define-syntax name
                              (make-function 'name (quote-syntax (x ...)) (quote-syntax body)))
                          decls)
                    out defs)]
           [(cp-define x:id e:expr)
            (define s (fresh-name #'x))
            (values (cons #`(define-syntax x (make-variable-like-transformer
                                              (quote-syntax (varE '#,s))))
                          decls)
                    out
                    (cons (cons s #'e) defs))]
           [(cp-define . _)
            (raise-syntax-error 'define "expected (define id expr) or (define (f x ...) body)" f)]
           [(cp-racket r ...)
            (values (cons (list 'racket (syntax->list #'(r ...))) decls) out defs)]
           [(pr e:expr (~alt (~optional (~seq #:given c:expr))
                             (~optional (~seq #:expect v:expr))
                             (~optional (~seq #:at-most bound:expr))
                             (~optional (~seq #:as as:id))
                             (~optional (~seq #:name nm:str))
                             (~optional (~seq #:source src:str))) ...)
            (define body
              (if (attribute c)
                  (with-syntax ([(tmp) (generate-temporaries '(observation))])
                    #`(cp-let ([tmp (cp-observe #,(attribute c))]) e))
                  #'e))
            (define label
              (or (and (attribute nm) (syntax-e (attribute nm)))
                  (if (attribute c)
                      (format "Pr[~s | ~s]" (syntax->datum #'e) (syntax->datum (attribute c)))
                      (format "Pr[~s]" (syntax->datum #'e)))))
            (values decls
                    (cons (finish (attribute as)
                                  #`(report #,label
                                            #,(wrap defs body)
                                            #,(opt (attribute v))
                                            #,(opt (attribute bound))
                                            #,(opt (attribute src))))
                          out)
                    defs)]
           ;; Attack games in Boneh–Shoup define an advantage over two
           ;; experiments: |Pr[W0] − Pr[W1]|, Wb the event that A outputs 1 in
           ;; Experiment b
           [(adv w0:expr w1:expr
                 (~alt (~optional (~seq #:expect v:expr))
                       (~optional (~seq #:at-most bound:expr))
                       (~optional (~seq #:as as:id))
                       (~optional (~seq #:name nm:str))
                       (~optional (~seq #:source src:str))) ...)
            (values decls
                    (cons (finish (attribute as)
                                  #`(report-adv #,(or (and (attribute nm) (syntax-e (attribute nm)))
                                                      (format "|Pr[~s] − Pr[~s]|" (syntax->datum #'w0)
                                                              (syntax->datum #'w1)))
                                                #,(wrap defs #'w0)
                                                #,(wrap defs #'w1)
                                                #,(opt (attribute v))
                                                #,(opt (attribute bound))
                                                #,(opt (attribute src))))
                          out)
                    defs)]
           ;; the statistical distance Δ[P0, P1] between the adversary's views,
           ;; the best advantage of any adversary (Boneh–Shoup Thm 3.10)
           [(best-adv v0:expr v1:expr
                      (~alt (~optional (~seq #:expect ev:expr))
                            (~optional (~seq #:at-most bound:expr))
                            (~optional (~seq #:as as:id))
                            (~optional (~seq #:name nm:str))
                            (~optional (~seq #:source src:str))) ...)
            (values decls
                    (cons (finish (attribute as)
                                  #`(report-best #,(or (and (attribute nm) (syntax-e (attribute nm)))
                                                       (format "Δ[~s, ~s]" (syntax->datum #'v0)
                                                               (syntax->datum #'v1)))
                                                 #,(wrap defs #'v0)
                                                 #,(wrap defs #'v1)
                                                 #,(opt (attribute ev))
                                                 #,(opt (attribute bound))
                                                 #,(opt (attribute src))))
                          out)
                    defs)]
           ;; a sequence of games, Game 0, Game 1, ..., with Wj the event in Game j
           [(games [game:expr (~optional change:str)] ...+
                   (~alt (~optional (~seq #:expect (ep:number ...)))
                         (~optional (~seq #:as as:id))
                         (~optional (~seq #:source src:str))) ...)
            (define changes
              (for/list ([r (in-list (attribute change))]) (and r (syntax-e r))))
            (values decls
                    (cons (finish (attribute as)
                                  #`(report-games
                                     (list #,@(for/list ([g (in-list (syntax->list #'(game ...)))])
                                                (wrap defs g)))
                                     '#,changes
                                     #,(if (attribute ep)
                                           #`(quote #,(map syntax-e (attribute ep)))
                                           #'#f)
                                     #,(opt (attribute src))))
                          out)
                    defs)]
           ;; the Difference Lemma (Boneh–Shoup Thm 4.7): w0, w1 and z share
           ;; randomness through top-level defines, i.e. one probability space
           [(difference-lemma w0:expr w1:expr #:Z z:expr
                              (~alt (~optional (~seq #:expect ev:expr))
                                    (~optional (~seq #:as as:id))
                                    (~optional (~seq #:name nm:str))
                                    (~optional (~seq #:source src:str))) ...)
            (values decls
                    (cons (finish (attribute as)
                                  #`(report-difference
                                     #,(or (and (attribute nm) (syntax-e (attribute nm)))
                                           (format "|Pr[~s] − Pr[~s]|" (syntax->datum #'w0)
                                                   (syntax->datum #'w1)))
                                     #,(wrap defs #'w0)
                                     #,(wrap defs #'w1)
                                     #,(wrap defs #'z)
                                     ;; one program: do W0 and W1 differ when Z does not occur?
                                     #,(wrap defs #'(cp-and (cp-not z) (cp-xor w0 w1)))
                                     #,(opt (attribute ev))
                                     #,(opt (attribute src))))
                          out)
                    defs)]
           [(require . _)
            (values (cons f decls) out defs)]
           ;; a query form that matched none of the patterns above
           [((~and head (~or* pr adv best-adv games difference-lemma)) . _)
            (raise-syntax-error
             (syntax-e #'head)
             (case (syntax-e #'head)
               [(pr) "expected (pr e option ...)"]
               [(adv) "expected (adv w0 w1 option ...), the events of Experiment 0 and Experiment 1"]
               [(best-adv) "expected (best-adv v0 v1 option ...), the adversary's views in the two experiments"]
               [(games) "expected (games [e \"game\"] [e \"change\"] ... option ...); #:expect takes a list of number literals"]
               [else "expected (difference-lemma w0 w1 #:Z z option ...)"])
             f)]
           [e
            (values decls
                    (cons #`(void (report #,(format "Pr[~s]" (syntax->datum #'e)) #,(wrap defs #'e) #f #f #f)) out)
                    defs)])))
     ;; the racket blocks become one submodule; lift reads it with local-require
     (define helper-forms
       (append* (for/list ([d (in-list (reverse decls))] #:when (pair? d)) (second d))))
     ;; a (require m) inside a racket block is re-exported, so lift sees m too
     (define required-libraries
       (append* (for/list ([h (in-list helper-forms)])
                  (syntax-parse h
                    #:datum-literals (require)
                    [(require spec ...)
                     (filter (λ (s) (or (identifier? s) (string? (syntax-e s))))
                             (syntax->list #'(spec ...)))]
                    [_ '()]))))
     (define other-decls (filter syntax? (reverse decls)))
     #`(#%module-begin
        (module cryptppl-helpers racket/base
          ;; the helpers and this provide share lang.rkt's racket/base
          ;; context, so all-defined-out sees them
          #,(racket-expr #'(provide (all-defined-out)))
          #,@(for/list ([m (in-list required-libraries)])
               (racket-expr #`(provide (all-from-out #,m))))
          #,@(map racket-expr helper-forms))
        #,@other-decls
        #,@(reverse out))]))

(define-syntax (cp-top-interaction stx)
  (syntax-parse stx
    [(_ . e) #`(void (report #,(format "Pr[~s]" (syntax->datum #'e)) e #f #f #f))]))


;; # Reporting

;; show : Number -> String
(define (show p)
  (if (and (exact? p) (not (integer? p)))
      (format "~a  (≈ ~a)" p (~r p #:precision 4))
      (format "~a" p)))

;; show-dist : (Hash Natural Number) -> String
(define (show-dist d)
  (string-append
   "{"
   (string-join (for/list ([k (sort (hash-keys d) <)])
                  (format "~a: ~a" k (hash-ref d k)))
                ", ")
   "}"))

;; conclude : Symbol String Number (U Number #f) (U Number #f) (U String #f) -> Number
;; Check #:expect and #:at-most, print one line, and return the value.
(define (conclude who label value expect bound source)
  (when (and expect (not (= value expect)))
    (error who "~a: expected ~a, got ~a" label expect value))
  (when (and bound (> value bound))
    (error who "~a: ~a exceeds the bound ~a" label value bound))
  (printf "~a = ~a~a~a~a\n"
          label (show value)
          (if bound (format " ≤ ~a" bound) "")
          (if (or expect bound) "  ✓" "")
          (if source (format "  (~a)" source) ""))
  value)

;; report : String CryptPPL (U Number #f) (U Number #f) (U String #f) -> (U Number Void)
;; A Boolean query prints and returns Pr[e] (or Pr[e | c]);
;; a numeric query prints the full distribution.
(define (report label prog expect bound source)
  (define d (compiler-dist prog))
  (cond
    [(andmap boolean? (hash-keys d))
     (conclude 'pr label (hash-ref d #t 0) expect bound source)]
    [else
     (when (or expect bound)
       (error 'pr "~a: #:expect and #:at-most only apply to Boolean queries" label))
     ;; Pr[e] or Pr[e | c] is printed as dist(e) or dist(e | c)
     (define dist-label
       (if (regexp-match? #rx"^Pr\\[.*\\]$" label)
           (string-append "dist(" (substring label 3 (- (string-length label) 1)) ")")
           (string-append label ":")))
     (printf "~a ~a\n" dist-label (show-dist d))]))

;; report-adv : String CryptPPL CryptPPL (U Number #f) (U Number #f) (U String #f) -> Number
(define (report-adv label prog0 prog1 expect bound source)
  (conclude 'adv label (abs (- (compiler prog0) (compiler prog1))) expect bound source))

;; report-best : String CryptPPL CryptPPL (U Number #f) (U Number #f) (U String #f) -> Number
(define (report-best label prog0 prog1 expect bound source)
  (conclude 'best-adv label (stat-dist (compiler-dist prog0) (compiler-dist prog1))
            expect bound source))

;; report-games : (Listof CryptPPL) (Listof (U String #f)) (U (Listof Number) #f)
;;                (U String #f) -> Number
;; A sequence of games as in Boneh–Shoup: prints Pr[Wj] for each Game j and
;; |Pr[Wj] − Pr[Wj−1]| with what changed, and checks that
;; |Pr[W0] − Pr[Wn]| ≤ Σ |Pr[Wj] − Pr[Wj−1]|. Returns |Pr[W0] − Pr[Wn]|.
(define (report-games progs changes expect source)
  (define probs (map compiler progs))
  (when (and expect (not (and (= (length expect) (length probs)) (andmap = expect probs))))
    (error 'games "expected Pr[W0], Pr[W1], ... = ~a, got ~a" expect probs))
  (define n (- (length probs) 1))
  (define steps (for/list ([a (in-list probs)] [b (in-list (cdr probs))]) (abs (- b a))))
  (define total (apply + steps))
  (define end-to-end (abs (- (first probs) (last probs))))
  (unless (<= end-to-end total)
    (error 'games "|Pr[W0] − Pr[W~a]| = ~a exceeds the sum of the steps ~a" n end-to-end total))
  (printf "Sequence of games~a\n" (if source (format "  (~a)" source) ""))
  (printf "  Game 0   Pr[W0] = ~a~a\n" (~a (first probs) #:min-width 6)
          (if (first changes) (format "~a~a" (make-string 30 #\space) (first changes)) ""))
  (for ([j (in-naturals 1)] [p (in-list (cdr probs))] [s (in-list steps)] [c (in-list (cdr changes))])
    (printf "  Game ~a   Pr[W~a] = ~a  |Pr[W~a] − Pr[W~a]| = ~a~a\n"
            j j (~a p #:min-width 6) j (- j 1) (~a s #:min-width 6)
            (if c (format "  ~a" c) "")))
  (printf "  |Pr[W0] − Pr[W~a]| = ~a ≤ Σ = ~a  ✓\n" n end-to-end total)
  end-to-end)

;; report-difference : String CryptPPL CryptPPL CryptPPL CryptPPL (U Number #f)
;;                     (U String #f) -> Number
;; The Difference Lemma (Boneh–Shoup Thm 4.7): checks the hypothesis
;; W0 ∧ ¬Z ⇔ W1 ∧ ¬Z exactly, then that |Pr[W0] − Pr[W1]| ≤ Pr[Z].
(define (report-difference label prog0 prog1 prog-z prog-differ expect source)
  (define differ (compiler prog-differ))
  (unless (zero? differ)
    (error 'difference-lemma "~a: W0 ∧ ¬Z and W1 ∧ ¬Z differ with probability ~a" label differ))
  (define value (abs (- (compiler prog0) (compiler prog1))))
  (define pz (compiler prog-z))
  (when (and expect (not (= value expect)))
    (error 'difference-lemma "~a: expected ~a, got ~a" label expect value))
  (unless (<= value pz)
    (error 'difference-lemma "~a: ~a exceeds Pr[Z] = ~a" label value pz))
  (printf "~a = ~a ≤ Pr[Z] = ~a  ✓  (the games agree unless Z ✓)~a\n"
          label (show value) pz (if source (format "  (~a)" source) ""))
  value)
