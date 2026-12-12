#lang cryptppl
;; Demo: Monty Hall in #lang cryptppl (the model from homework 1).
;; Run with:  racket demos/monty.rkt

;; the car is behind door 1, 2 or 3; you pick door 1
(define door1 (flip 1/3))
(define door2 (and (not door1) (flip 1/2)))
(define door3 (and (not door1) (not door2)))

;; the host opens door 3: always if the car is behind door 2,
;; half the time if it is behind door 1, never if it is behind door 3
(pr door1 #:expect 1/3)
(pr door1 #:given (or (and door1 (flip 1/2)) door2) #:expect 1/3)
(pr door2 #:given (or (and door1 (flip 1/2)) door2) #:expect 2/3)
