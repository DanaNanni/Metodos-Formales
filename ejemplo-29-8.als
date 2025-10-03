abstract sig A {}
sig B extends A {}
sig C extends A {}

//A = B+C

run ExtendsAbstract {some A}

run Hay3By1C { #B=3 and #C=1 }

run Hay3By1CscopeModif { #B=3 and #C=1 } for 5

assert AnoTieneAtomosPropios { A=B+C }
// si pongo la {} en el check evalua el vacio, si agrego {} tengo que poner A=B+C tambien entre {}
check AnoTieneAtomosPropios for 10
