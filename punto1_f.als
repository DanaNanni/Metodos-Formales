sig T {}
sig U {}

sig S {r: set T} //para todo numero

run HayUnTqueNoCumple { some t: T | t !in S.r }
