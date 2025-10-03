sig Objeto {}//como Objeto no es abstracta, se permite tener todo tipo de objetos
sig Llave, Valor extends Objeto { } 
sig Mapeo {map : Llave set -> lone Valor}

//B) actualmente puedo tener un objeto que no sea Llave o Valor ya que no tiene ningun limite con el objeto, agregar fact
//B)no existen objetos que no sean llave ni valor
fact { all o: Objeto | (o in Llave) or (o in Valor)}

-- Objetivo: se desea que el mapeo sea parcial
fact {( Llave ! in (Mapeo.map).Valor or Valor ! in Mapeo.map[Llave] )}
fact { #Llave > 0 and #Valor>0 and #Mapeo>0}
//B) como se creo un objeto que no es llave ni valor se agrega un fact para que esto no ocurra
run ExisteUnObjetoQueNoSeaLlaveOValor{Objeto !in (Llave + Valor) } for 10

//C) se desea verificar que la relacion sea parcial por lo que se quiere ver que no todas las llaves o valores esten necesariamente relacionadas
assert LaRelacionLlaveValorEsParcial {  (some l: Llave | all m: Mapeo | l not in m.map.Valor) or
    							(some v: Valor | all m: Mapeo | v not in m.map[Llave])}
check  LaRelacionLlaveValorEsParcial for 10
--Conclusion: actualmente se permite que mi relacion sea total, por lo que se necesita un fact que limite esto para que mi funcion sea parcial.
-- al agregar el fact, ya no se generan instancias.

//D) se busca generar instancias donde una llave o un valor no este en un mapeo, ya en el ejercicio anterior controlamos que esto pase pero ahora
-- vamos a validarlo

run HayUnaLlaveQueNoEstaEnUnMapeo { some l: Llave | l ! in (Mapeo.map).Valor } for 5
/**
this/Objeto={Llave$0, Valor$0}
this/Llave={Llave$0}
this/Valor={Valor$0}
this/Mapeo={Mapeo$0, Mapeo$1}
this/Mapeo<:map={Mapeo$0->Llave$0->Valor$0, Mapeo$1->Llave$0->Valor$0}
skolem $LaRelacionLlaveValorEsParcial_m={Llave$0->Mapeo$1}
skolem $LaRelacionLlaveValorEsParcial_m'={Valor$0->Mapeo$0}
*/

run HayUnValorQueNoEstaEnUnMapeo { some v: Valor | v ! in Mapeo.map[Llave] } for 5
/**
this/Objeto={Llave$0, Llave$1, Llave$2, Valor$0, Valor$1}
this/Llave={Llave$0, Llave$1, Llave$2}
this/Valor={Valor$0, Valor$1}
this/Mapeo={Mapeo$0}
this/Mapeo<:map={Mapeo$0->Llave$2->Valor$0}
skolem $HayUnValorQueNoEstaEnUnMapeo_v={Valor$1}
*/

-- Conclusion de ambos run: actualmente se verifica correctamente que existan valores o llaves que no se relacionen en el mapeo

--E) Objetivo: se desea verificar si hay dos valores associadas a la misma llave
run hayDosValoresEnUnaLlave { some l: Llave, v1, v2: Valor | l in (Mapeo.map).v1 and l in (Mapeo.map).v2 and v1 != v2 } for 5
/**
this/Objeto={Llave$0, Llave$1, Valor$0, Valor$1, Valor$2}
this/Llave={Llave$0, Llave$1}
this/Valor={Valor$0, Valor$1, Valor$2}
this/Mapeo={Mapeo$0, Mapeo$1}
this/Mapeo<:map={Mapeo$0->Llave$0->Valor$1, Mapeo$0->Llave$1->Valor$2, Mapeo$1->Llave$0->Valor$1, Mapeo$1->Llave$1->Valor$1}
skolem $hayDosValoresEnUnaLlave_l={Llave$1}
skolem $hayDosValoresEnUnaLlave_v1={Valor$2}
skolem $hayDosValoresEnUnaLlave_v2={Valor$1}
*/
--Conclusion: si puede haber mas de un valor para una llave
