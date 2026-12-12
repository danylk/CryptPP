#lang racket
;; Tests for observeE (P6), in the class form: (observeE e) conditions on the
;; Boolean e and returns #t.
(require rackunit cryptppl/pipeline)


;; # The examples from homework 1

(test-case "homework: Pr[x | x ∨ y] = 2/3"
  (check-equal? (compiler (letE 'x (flipE 1/2)
                                (letE 'y (flipE 1/2)
                                      (letE 'tmp (observeE (orE (varE 'x) (varE 'y)))
                                            (varE 'x)))))
                2/3))

(test-case "homework: observing inside andE, Pr[y | x] = 1/3"
  (check-equal? (compiler (letE 'x (flipE 1/2)
                                (letE 'y (flipE 1/3)
                                      (andE (observeE (varE 'x)) (varE 'y)))))
                1/3))

;; monty : (CryptPPL -> CryptPPL) Boolean -> CryptPPL
;; The Monty Hall model from homework 1: the car is behind door 1, 2 or 3;
;; you pick door 1, and optionally the host is observed opening door 3.
(define (monty answer observe?)
  (letE 'door1 (flipE 1/3)
        (letE 'door2 (andE (notE (varE 'door1)) (flipE 1/2))
              (letE 'door3 (andE (notE (varE 'door1)) (notE (varE 'door2)))
                    (if observe?
                        (letE 'tmp (observeE (orE (andE (varE 'door1) (flipE 1/2))
                                                  (varE 'door2)))
                              answer)
                        answer)))))

(test-case "homework: Monty Hall"
  ;; monty1: before the host opens a door
  (check-equal? (compiler (monty (varE 'door1) #f)) 1/3)
  ;; monty2: staying with door 1 after the host opens door 3
  (check-equal? (compiler (monty (varE 'door1) #t)) 1/3)
  ;; monty3: switching to door 2
  (check-equal? (compiler (monty (varE 'door2) #t)) 2/3))


;; # Basic behaviour

(test-case "observeE returns #t"
  (check-equal? (compiler (observeE (flipE 1/2))) 1)
  (check-equal? (compiler-dist (observeE (flipE 1/2))) (hash #t 1)))

(test-case "observeE conditions the distribution"
  (check-equal? (compiler-dist (letE 'x (flipE 1/2)
                                     (letE 'y (flipE 1/2)
                                           (letE 'tmp (observeE (orE (varE 'x) (varE 'y)))
                                                 (varE 'x)))))
                (hash #t 2/3 #f 1/3)))

(test-case "observing #t changes nothing"
  (check-equal? (compiler (letE 'tmp (observeE #t) (flipE 1/3))) 1/3)
  (check-equal? (compiler-dist (letE 'tmp (observeE #t) (bitsE 1))) (hash 0 1/2 1 1/2)))

(test-case "an impossible observation is an error"
  (check-exn #rx"probability 0" (λ () (compiler (observeE #f))))
  (check-exn #rx"probability 0" (λ () (compiler-dist (letE 'tmp (observeE #f) (natE 1))))))

(test-case "two observations both apply"
  ;; Pr[x | x ∨ y, y] = Pr[x] = 1/2
  (check-equal? (compiler (letE 'x (flipE 1/2)
                                (letE 'y (flipE 1/2)
                                      (letE 'o1 (observeE (orE (varE 'x) (varE 'y)))
                                            (letE 'o2 (observeE (varE 'y))
                                                  (varE 'x))))))
                1/2))

(test-case "rejection sampling: two fair bits conditioned on not 3"
  (check-equal? (compiler-dist (letE 'u (bitsE 2)
                                     (letE 'tmp (observeE (notE (eqE (varE 'u) (natE 3))))
                                           (varE 'u))))
                (hash 0 1/3 1 1/3 2 1/3)))


;; # Observations inside branches (an extension: the class language has no ifE)

(test-case "an observation inside a branch only constrains that branch"
  ;; obs = ¬c ∨ x, Pr[obs] = 3/4; result is c ∨ x; Pr[result ∧ obs] = 1/2
  (check-equal? (compiler (letE 'c (flipE 1/2)
                                (letE 'x (flipE 1/2)
                                      (ifE (varE 'c) (observeE (varE 'x)) (varE 'x)))))
                2/3)
  ;; observing #f in the else branch forces the then branch
  (check-equal? (compiler (letE 'c (flipE 1/2)
                                (ifE (varE 'c) (varE 'c) (observeE #f))))
                1))


;; # What a ciphertext reveals

(test-case "posterior of a key"
  ;; one-time pad, known message 1, observed ciphertext 3: the key must be 2
  (check-equal? (compiler (letE 'k (bitsE 2)
                                (letE 'tmp (observeE (eqE (xorE (varE 'k) (natE 1)) (natE 3)))
                                      (eqE (varE 'k) (natE 2)))))
                1))

(test-case "two-time pad: knowing m1 = 1 and seeing c1 = 3, c2 = 0 pins down m2 = 2"
  (check-equal? (compiler-dist
                 (letE 'k (bitsE 2)
                       (letE 'm2 (bitsE 2)
                             (letE 'tmp (observeE (andE (eqE (xorE (varE 'k) (natE 1)) (natE 3))
                                                        (eqE (xorE (varE 'k) (varE 'm2)) (natE 0))))
                                   (varE 'm2)))))
                (hash 2 1)))

(test-case "one ciphertext alone says nothing about an unknown message"
  (check-equal? (compiler-dist
                 (letE 'k (bitsE 2)
                       (letE 'm (bitsE 2)
                             (letE 'tmp (observeE (eqE (xorE (varE 'k) (varE 'm)) (natE 0)))
                                   (varE 'm)))))
                (hash 0 1/4 1 1/4 2 1/4 3 1/4)))


;; # The symbolic-execution interface

(test-case "symbolic-execution returns the observation as its third value"
  ;; the value is #t, and the observation is the flip itself
  (check-equal? (call-with-values (λ () (symbolic-execution (observeE (flipE 1/2)))) list)
                (list #t (hash 0 1/2) (varF 0)))
  ;; a program without observeE has observation #t
  (check-equal? (call-with-values (λ () (symbolic-execution (flipE 1/3))) list)
                (list (varF 0) (hash 0 1/3) #t)))

(test-case "the observed expression must be a Boolean"
  (check-exn #rx"observeE" (λ () (compiler (observeE (natE 1))))))
