sig T {}
sig U {}

sig S {r: T lone -> U}
 //S tiene una relación r donde cada T puede estar relacionado con como máximo un U (0 ó 1 U por cada T)

run TestaRelacionadoConMasDeUnaU { some u: U | #{ s: S, t: T | u in s.r[t]} > 1 } 
//al menos una u tal que en el conjunto s*,t,u* u no se repita
