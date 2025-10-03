
sig T {}
sig U {}

sig S { r: T set -> set U} //para todo t y para todo u

run existeTqueNoSeRelacioneConU {some t: T | no (S.r[t]) }
