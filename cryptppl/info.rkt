#lang info
(define collection "cryptppl")
(define deps '("base" "memoize"))
(define build-deps '("rackunit-lib"))

;; roulette-test.rkt is written in Roulette's #lang, so it needs the roulette
;; package; leave it out of compiling and testing the collection.
(define compile-omit-paths '("correctness/roulette-test.rkt"))
(define test-omit-paths '("correctness/roulette-test.rkt"))
