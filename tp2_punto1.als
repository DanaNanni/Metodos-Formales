sig Colegio { miembros: some Persona, titulares: some Persona, suplentes: set Persona, id: one ID }
sig Provincial, Nacional extends Colegio {}
sig ID {}
sig Persona { dni: one DNI, matricula: lone Matricula }
sig Contador, Abogado, Farmaceutico extends Persona {}
sig DNI {}
abstract sig Matricula {}
sig MatriculaC, MatriculaA, MatriculaF extends Matricula {}

fact {all disj p1, p2: Persona | p1.dni != p2.dni}

fact {no disj p1, p2: Persona | (some p1.matricula) and (some p2.matricula) and (p1.matricula = p2.matricula)}

//fact {all disj c1, c2: Colegio | c1.id != c2.id} -- comentado para modelar dinamica
fact {all disj c1,c2: Colegio | (c1.id != c2.id implies c2 != c1) or (some p: Persona | c1.id = c2.id implies c1.miembros + p = c2.miembros)}

fact {Colegio = (Provincial+Nacional)}

fact {all c: Colegio | no (c.titulares & c.suplentes)}

fact {all c: Colegio | (c.titulares + c.suplentes) in c.miembros}

fact {all p: Persona | (some (MatriculaC & p.matricula)) implies (p in Contador)}

fact {all p: Persona | (some (MatriculaA & p.matricula)) implies (p in Abogado)}

fact {all p: Persona | (some (MatriculaF & p.matricula)) implies (p in Farmaceutico)}

fact {all p1, p2: Persona, c: Colegio | ((p1 in c.miembros) and (p2 in c.miembros))
	implies (mismaProfesion[p1,p2] and matriculadosParaMismaProfesion[p1,p2])}

fact {all c: Provincial | (#c.titulares =< 3) and (#c.suplentes =< #c.titulares)}

fact {all c: Nacional | (#c.titulares < 5) and (#c.suplentes =< 2)}

pred mismaProfesion[p1, p2: Persona] { (p1+p2 in Contador) or (p1+p2 in Abogado) or (p1+p2 in Farmaceutico) }

pred matriculadosParaMismaProfesion[p1, p2: Persona] { ((some (p1.matricula & MatriculaC)) and (some (p2.matricula & MatriculaC))) or
									   ((some (p1.matricula & MatriculaA)) and (some (p2.matricula & MatriculaA))) or
									   ((some (p1.matricula & MatriculaF)) and (some (p2.matricula & MatriculaF)))
									 }
----------------------------- PUNTO B -------------------------------------
--predicado original: 
pred agregarMiembro[c1, c2: Colegio, p: Persona] {
			(no c3: Nacional | (p in c3.(titulares+suplentes))) and 
//c3 es provincial (solo hay dos colegios provincial y nacional si no es nacional entonces es provincial
--(p in c3.(titulares+suplentes))) significa que p es titular o sumplente de c3
			(p in c2.miembros) and (c1.titulares in c2.titulares) and
--(p in c2.miembros) significa que p es miembro de c2 y (c1.titulares in c2.titulares) los titulares de c1 estan en los titulares de c2
			(c1.suplentes in c2.suplentes)
--(c1.suplentes in c2.suplentes) los suplentes de c1 estan en los suplentes de c2, c2 puede tener mas titulars y suplentes
}


--primero veo si se generan instancias con un run {}
run {some c1, c2: Colegio, p: Persona | agregarMiembro[c1,c2,p]} for 10
-- se generaron instancias

--Objetivo: que se agregue correctamente un miembro
run SeAgregaUnMiembroAc2 {some disj c1, c2: Colegio, p: Persona | c2.miembros = c1.miembros + p and agregarMiembro[c1,c2,p]}
--conclusion: p no se agrego correctamente ya que no se agrego nunca otro p ya que desde un principio esta en ambos colegios ademas
-- ya desde aca podemos ver que no se agregan exclusivamente contadores
/*
this/Colegio<:miembros={Provincial$0->Farmaceutico$0, Provincial$1->Farmaceutico$0}
skolem $c1={Provincial$1}
skolem $c2={Provincial$0}
skolem $p={Farmaceutico$0}
*/

--Objetivo: que c1 y c2 sean el mismo colegio en distintas etapas (c1 + p = c2)
run c1yc2SonElMismoColegio {some disj c1, c2: Colegio, p: Persona | c2.id = c1.id and agregarMiembro[c1,c2,p]}
--Conclusion: no se generan instancias, hay un fact que lo evita. Al comentar el fact genera estas instancias:
/*
this/Colegio<:miembros={Provincial$0->Abogado$0, Provincial$0->Abogado$1, Provincial$1->Abogado$1}
skolem $c1={Provincial$1}
skolem $c2={Provincial$0}
skolem $p={Abogado$1}
*/
--estas instancias siguen siendo incorrectas ya qye si agrego a abogado1 no deberia estar en ambos colegios.

/* añadir una persona al conjunto de miembros de un colegio provincial de contadores. Esta accion es posible
siempre y cuando la persona pertenezca al consejo directivo de un colegio nacional para esa profesion: */

--Comienzo la correccion:

pred agregarMiembroV2[c1, c2: Colegio, p: Persona] { 
	--precondicion			
	some c3: Nacional | (p in c3.(titulares+suplentes)) and -- aca c3 debe ser nacional, por lo que se cambio no a some
	(p !in c1.miembros) and --esto asegura que en primeras instancias p no este en c1 para agregarlo a c2, por lo que se cambio in por !in y c2 a c1
	(c1.titulares in c2.titulares) and (c1.suplentes in c2.suplentes) and --esta parte es consistente
	(c1.id != c3.id) and --c3 no deberia ser el mismo colegio que c1
	(c1 in Provincial) and (c2 in Provincial) and  -- c1 y c2 deben ser provinciales
	((c1.miembros & Contador) = c1.miembros) and -- c1 debe ser colegio de contadores
	((c3.miembros & Contador) = c3.miembros) and -- c3 debe ser un colegio de contadores tambien
	(p in Contador) and -- p debe ser un contador 
	--poscondicion
	(c2.miembros = (c1.miembros + p)) and -- se agrega p a c1
	--marco
	(c1.id = c2.id) -- c1 y c2 son el mismo colegio
}

--objetivo: generar instancias
run {some c1, c2: Colegio, p: Persona | agregarMiembroV2[c1,c2,p]} for 10

----------------------------- PUNTO C -------------------------------------

-- Casos de Exito
run caso1E {some c1, c2: Colegio, p: Persona | p !in Contador and not agregarMiembroV2[c1,c2,p]}
run caso2E {some c1, c2: Colegio, p: Persona | p !in Nacional.miembros and not agregarMiembroV2[c1,c2,p]}
run caso3E {some c1, c2: Colegio, p: Persona | c1.id != c2.id and not agregarMiembroV2[c1,c2,p]}

-- Casos de No Exito
run caso1NE {some c1, c2 : Colegio, p : Persona | c1 !in Provincial and agregarMiembroV2[c1,c2,p]}
run caso2NE {some c1, c2 : Colegio, p : Persona | p !in Contador and agregarMiembroV2[c1,c2,p]} 
run caso3NE {some c1, c2 : Colegio, p : Persona | c2 !in Provincial and agregarMiembroV2[c1,c2,p]}

/** ejemplo thiago:
pred agregarMiembroV2[c1: Colegio, c2:Colegio, p: Persona] {
	some c : Nacional |
	-- precondciiones
	c1.id != c.id and
	p in c.miembros and
	p !in c1.miembros and
	c1 in Provincial and
	(c1.miembros & Contador) = (c1.miembros) and
	c1 != c and
	c2 in Provincial and
	-- poscondiciones
	c2.miembros = c1.miembros + p and
	-- marco
	c1.id = c2.id 
}

run test {some c1, c2 : Colegio, p : Persona | agregarMiembroV2[c1,c2,p]}

-- Casos de Exito
run caso1E {some c1, c2 : Colegio, p : Persona | p !in Contador and not agregarMiembroV2[c1,c2,p]}

-- Casos de No Exito
run caso1NE {some c1, c2 : Colegio, p : Persona | c1 !in Provincial and agregarMiembroV2[c1,c2,p]}

run caso2NE {some c1, c2 : Colegio, p : Persona | p !in Contador and agregarMiembroV2[c1,c2,p]} 
*/

----------------------------- PUNTO D -------------------------------------
/*Defina una funcion que permita obtener el conjunto de abogados o farmaceuticos que son consejeros titulares del consejo directivo de al 
menos un colegio y son consejeros suplentes de a lo sumo un colegio. Brinde comandos para validar la funcion definida, y en caso de utilizar el 
evaluador almacene capturas de pantalla de las pruebas realizadas.*/

fun conjuntoAbogadoOFarmaceuticoTitularesEnC1ySuplentesEnC2[]: set (Abogado + Farmaceutico) {
	{ p: (Abogado + Farmaceutico) |
	(some  c1, c2: Colegio | p in c1.titulares and p in c2.suplentes and c1 != c2) }
}

pred existenAbogadosOFarmaceuticosQueSeanTitularesYSuplentes {
	#conjuntoAbogadoOFarmaceuticoTitularesEnC1ySuplentesEnC2 >= 5 
}

run { existenAbogadosOFarmaceuticosQueSeanTitularesYSuplentes } for 10

----------------------------- PUNTO E -------------------------------------
/*Defina un predicado que modele el comportamiento de realizar el traspaso de un consejero suplente del consejo directivo de un 
colegio a su conjunto de consejeros titulares:
		suplenteATitular[c1, c2: Colegio, p: Persona]
Para que dicha accion pueda realizarse la persona no debe formar parte del consejo directivo de un colegio con distinto identificador 
que el colegio para el cual se esta realizando el traspaso. Ademas, luego del traspaso, el colegio debera contar con al menos un 
consejero suplente. Debera explicitarse toda pre y postcondicion asociada a la accion, incluyendo las indicadas en la descripcion brindada, 
ası como tambien las condiciones de marco.
Valide el predicado definido, considerando al menos 3 casos de exito y 3 casos de no exito. */

pred suplenteATitular[c1,c2: Colegio,p: Persona] { 
	--Precondicion
	p in c1.suplentes and --p debe ser suplente
	#c1.suplentes > 1 and --deben haber al menos 2 suplentes el colegio no puede quedarse sin suplentes
	( (c1 in Nacional and c2 in Nacional) or (c1 in Provincial and c2 in Provincial) ) and --o ambos colegios son provinciales o ambos nacionales
	c1.titulares in c2.titulares and -- c1 y c2 deben tener los mismos titulares (hago in para que no se pise con la poscondicion)
	#c2.titulares < 4 and -- debo tener menos de 4 para agregar un titular
	--poscondicion
	c2.titulares = c1.titulares + p and
	c2.suplentes = c1.suplentes - p and 	
	--marco
	c1.id = c2.id
}

--Casos de Exito----
run yaEsTitular {some c1, c2 : Colegio, p : Persona | p in c1.titulares and not suplenteATitular[c1,c2,p] } --si p es titular no debe agregar
run seTransladaCorrectamente {some c1, c2 : Colegio, p : Persona | suplenteATitular[c1,c2,p] }
run soloHayUnSuplente {some c1, c2 : Colegio, p : Persona | #c1.suplentes = 1 and not suplenteATitular[c1,c2,p] } --si tengo un suplente no tengo que agregar

--Casos de NoExito---
run distintosColegios {some c1, c2 : Colegio, p : Persona | c1.id != c2.id and suplenteATitular[c1,c2,p] }
run hay4Titulares {some c1, c2 : Colegio, p : Persona | #c1.suplentes = 4 and suplenteATitular[c1,c2,p] }
run c1Provincialc2Nacional {some c1, c2 : Colegio, p : Persona | c1 in Provincial and c2 in Nacional and suplenteATitular[c1,c2,p] }



