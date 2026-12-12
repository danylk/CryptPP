#lang racket/base

;; #lang cryptppl
;; The reader is plain S-expressions; the module language is cryptppl/lang.

(module reader syntax/module-reader
  cryptppl/lang)
