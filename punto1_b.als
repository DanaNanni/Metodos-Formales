sig T {}
sig U {}

sig S {r: one T}
//para cada S existe un unico T

run TnoEsUnico { some t: T | #{s: S | t in s.r} > 1 }
//al menos un t donde t se repita
