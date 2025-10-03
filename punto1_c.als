sig T {}
sig U {}

sig S {r: T -> one U} //Para cada S, todos los T tienen exactamente un U
/*Si T son "Estudiantes", U son "Calificaciones", y S es "Examen", entonces 
cada examen tiene una función que asigna exactamente 
una calificación a cada estudiante**/

run seAsignaronMasDe1UaT { some u: U | #{ s: S, t: T | u in s.r[t]} > 1 }
//al menos una u tal que una combinacion de s,t,u no tenga mas de un u para una t.
