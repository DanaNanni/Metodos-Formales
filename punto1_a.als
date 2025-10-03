/*Considere en cada inciso, el modelo definido por las signaturas T, U y S. 
Genere con la herramienta instancias del modelo. Puede pensar en ejemplos de 
instancias inv´alidas para cada caso? Por qu´e ser´ıan inv´alidas?
**/

sig T {}
sig U {}

sig S { r: lone T } //uno o cero

run TseUsaEnMasDe1 { some t: T | #{s: S | t in s.r} > 1 }

