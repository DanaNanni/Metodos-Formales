sig T {}
sig U {}

sig S {r: T one -> U}

run ExisteMasDeUnTparaU { some t: T | #S.r[t] > 1 }
