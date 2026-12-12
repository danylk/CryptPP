#lang racket

(provide (struct-out andE)
         (struct-out orE)
         (struct-out xorE)
         (struct-out notE)
         (struct-out letE)
         (struct-out flipE)
         (struct-out ifE)
         (struct-out varE)
         (struct-out natE)
         (struct-out eqE)
         (struct-out bitsE)
         (struct-out concatE)
         (struct-out sliceE)
         (struct-out liftE)
         (struct-out uniformE)
         (struct-out observeE))

;; # CryptPPL DEFINITIONS

(struct andE (e1 e2) #:transparent)
(struct orE (e1 e2) #:transparent)
(struct xorE (e1 e2) #:transparent)
(struct notE (e) #:transparent)
(struct letE (var assgn body) #:transparent)
(struct flipE (p) #:transparent)
(struct varE (id) #:transparent)
(struct ifE (c t e) #:transparent)

(struct natE (n) #:transparent)
(struct eqE (e1 e2) #:transparent)
(struct bitsE (n) #:transparent)
(struct concatE (hi lo w) #:transparent)
(struct sliceE (e lo hi) #:transparent)
(struct liftE (f es) #:transparent)
(struct uniformE (p) #:transparent)
(struct observeE (e) #:transparent)
;; A CryptPPL is one of:
;; - #t
;; - #f
;; - (flipE Number)
;; - (notE CryptPPL)
;; - (andE CryptPPL CryptPPL)
;; - (orE CryptPPL CryptPPL)
;; - (xorE CryptPPL CryptPPL)
;; - (varE Symbol)
;; - (letE Symbol CryptPPL CryptPPL)
;; - (ifE CryptPPL CryptPPL CryptPPL)
;; - (natE Natural)
;; - (eqE CryptPPL CryptPPL)
;; - (bitsE Natural)
;; - (concatE CryptPPL CryptPPL Natural)
;; - (sliceE CryptPPL Natural Natural)
;; - (liftE (Natural ... -> (U Natural Boolean)) (Listof CryptPPL))
;; - (uniformE PositiveInteger)
;; - (observeE CryptPPL)          conditions on a Boolean; returns #t
;; Interpretation: A high-level syntax, probabilistic program.
;; Wherever a number is expected, a Boolean counts as 0 (#f) or 1 (#t).
