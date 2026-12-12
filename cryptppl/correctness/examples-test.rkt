#lang racket
;; Correctness: every model in examples/ against its textbook bound.
;; Each example is a #lang cryptppl file whose queries carry #:expect (the
;; exact value) and #:at-most (the textbook bound), so running it is the
;; check: a wrong value or a violated bound raises an error. This file runs
;; every example and also looks for each model's key numbers in its output.
(require rackunit racket/runtime-path)

(define-runtime-path examples "../examples")

;; run-example : String -> String
;; Runs examples/<name> in a fresh namespace and returns what it printed.
(define (run-example name)
  (parameterize ([current-namespace (make-base-namespace)])
    (with-output-to-string (λ () (dynamic-require (build-path examples name) #f)))))

;; key-numbers : (Listof (List String (Listof String)))
;; For each example, lines of output that must appear.
(define key-numbers
  '(("otp.rkt"           ("SSadv[A, E] = 0  ✓"
                          "max_A SSadv[A, E] = Δ[P0, P1] = 0 ≤ 0  ✓"))
    ("stream-cipher.rkt" ("Game 1   Pr[W1] = 1/2     |Pr[W1] − Pr[W0]| = 1/2"
                          "PRGadv[B, G] = 1/2  (≈ 0.5)  ✓"
                          "SSadv[A, E] = 1  ✓  (Thm 3.1, eq. 3.2"))
    ("prg.rkt"           ("PRGadv[A, G] = 3/4  (≈ 0.75)  ✓"
                          "max_A PRGadv[A, G] = Δ[P0, P1] = 3/4"))
    ("prf.rkt"           ("PRFadv[A, F] = 3/4  (≈ 0.75)  ✓"))
    ("prp.rkt"           ("PFadv[A2, X] = 1/4  (≈ 0.25) ≤ 1/2  ✓"
                          "PFadv[A3, X] = 5/8  (≈ 0.625) ≤ 9/8  ✓"))
    ("cpa.rkt"           ("CPAadv[A, E_det] = 1  ✓  (Example 5.1)"
                          "Game 3   Pr[W3] = 1/2     |Pr[W3] − Pr[W2]| = 1/8"
                          "PRFadv[B, F] = 3/8  (≈ 0.375)  ✓"
                          "|Pr[W3] − Pr[W2]| = 1/8  (≈ 0.125) ≤ Pr[Z] = 1/4  ✓"
                          "CPAadv*[A, E] = |Pr[W0] − 1/2| = 1/2  (≈ 0.5) ≤ 11/8  ✓"
                          "CPAadv[A, E_f] = 1/4  (≈ 0.25) ≤ 1/2  ✓"))
    ("cca.rkt"           ("CCAadv[A, E] = 1  ✓  (§9.2.1"
                          "Game 1   Pr[W1] = 1/2     |Pr[W1] − Pr[W0]| = 1/8"
                          "|Pr[W0] − Pr[W1]| = 1/8  (≈ 0.125) ≤ Pr[Z] = 1/4  ✓"
                          "Pr[Z] = MACadv[B_mac, I] = 1/4  (≈ 0.25) ≤ 1/4  ✓"
                          "CCAadv[A, E_EtM] = 1/4  (≈ 0.25) ≤ 1/2  ✓"))
    ("reed-solomon.rkt"  ("= 1/101  (≈ 0.0099) ≤ 3/101  ✓"))
    ("freivalds.rkt"     ("= 1/11  (≈ 0.0909) ≤ 1/11  ✓"))
    ("sum-check.rkt"     ("= 531/1331  (≈ 0.3989) ≤ 5/11  ✓"))
    ("monty.rkt"         ("= 2/3"))))

(test-case "every example is listed here"
  (check-equal? (sort (for/list ([f (directory-list examples)]
                                 #:when (regexp-match? #rx"[.]rkt$" (path->string f)))
                        (path->string f))
                      string<?)
                (sort (map first key-numbers) string<?)))

(for ([entry (in-list key-numbers)])
  (define name (first entry))
  (test-case name
    (define out (run-example name))
    (check-false (string-contains? out "✗") name)
    (for ([line (in-list (second entry))])
      (check-true (string-contains? out line) (format "~a: ~a" name line)))))
