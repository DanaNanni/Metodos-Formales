--===================================================
// Modelo original 

sig Colegio {	
			miembros: set Persona,
			titulares: set Persona,
			suplentes: some Persona,
			id: lone ID
	}
	
sig Provincial, Nacional extends Colegio {}
	
sig ID {}
	
sig Persona {
			dni: one DNI,
			matricula: set Matricula
	}
// crea un unico dni para todos
sig Contador, Abogado, Farmaceutico in Persona {} 
	
sig DNI {}
	
abstract sig Matricula {}
	
sig MatriculaC, MatriculaA, MatriculaF extends Matricula {}

-------- Hechos ------

fact {all p: Persona | (p in Contador) or (p in Abogado) or (p in Farmaceutico)}
//todas las personas tienen al menos una profesion

fact {all p1, p2: Persona | (p1.dni != p2.dni) implies (p1.matricula != p2.matricula)}
//las personas no pueden tener el mismo dni

fact {all disj c1, c2: Colegio | c1.id != c2.id}
//los colegios no pueden tener el mismo id

fact {all c: Colegio | c.titulares != c.suplentes}
//los profesores titulares no pueden ser suplentes

fact {all c: Colegio | c.miembros = c.titulares + c.suplentes}
//los miembros del colegio son todos los titulares y suplentes

fact {all disj p1, p2: Persona, c: Colegio | ((p1 in c.miembros) and (p2 in c.miembros)) 
								implies 
								(
									mismaProfesion[p1, p2] and 
									((some p1.matricula) or (some p2.matricula))
								) 
}
//si p1 y p2 tienen una profesion, ambos tienen que tener la misma profesion o no tener profesion

fact {all c: Provincial | #c.suplentes =< #c.titulares }
//los suplentes de un colegio provincial deben ser iguales o menores a la cantidad de titulares

fact {all c: Nacional | #c.titulares < 5 }
//los titulares de los colegios nacionales son 4 o menos

pred mismaProfesion[p1, p2: Persona] {
	(p1+p2 in Contador) or
	(p1+p2 in Abogado) or 
	(p1+p2 in Farmaceutico) 
}
//si uno de los dos es la profesion pedida da verdadero

--------prueba de validacion-------------

--Objetivo: asegurarnos que el modelos es consistente
run esConsistente { } for 10
--Conclusion: el analizador encontro instancias por lo tanto el modelo sin restricciones es consistente

--Objetivo: es posible que haya un colegio provincial
run ExistenColegiosProvincialesV1 { some c: Colegio | c in Provincial }
run ExistenColegiosProvincialesV2 { some Provincial }
run ExistenColegiosProvincialesV3 { #Provincial > 0 }
--Conclusion: el analizador encuentra instanciass donde hay colegios Provinciales, la primer instancia muestra un colegio (Provincial$0)

--Objetivo: garantizar que todos los colegios que son prvinciales o nacionales
assert NoHayColegiosQueNoSeanProvincialesNiNacionales { all c: Colegio | c in (Provincial+Nacional) }
check NoHayColegiosQueNoSeanProvincialesNiNacionales2 { Colegio = (Provincial+Nacional) } for 7
check NoHayColegiosQueNoSeanProvincialesNiNacionales for 7
--Conclusion: el comando encuentra contraejemplos. El primero de ellos muestra un colegio que no es nacional o provincial
--this/Colegio={Colegio$0, Nacional$0, Provincial$0}

--Objetivo: validar si es posible que haya personas sin profesion
run versionConCuantificador { some p: Persona | p !in Abogado and p !in Contador and p !in Farmaceutico}
run versionSinCuantificador { some Persona - (Abogado + Contador + Farmaceutico) }
--Conclusion: no hay instancias, sin embargo era esperable de acuerdo al problema que haya personas sin profesion  

--Objetivo: asegurarnos que las personas no tengan mas de una profesion
//si pongo no adelante es para decir que no tenga elementos si no digo que sea = a none para decir que no tiene elementos
assert TodasUnaOceroProfesion {all p: Persona | p !in Abogado&Contador and p !in Abogado&Farmaceutico and p !in Contador&Farmaceutico }
assert unaOceroProfesion { Abogado&Contador = none and no Abogado&Farmaceutico and Contador&Farmaceutico = none } //fijarme si los conjuntos sson disjuntos
check TodasUnaOceroProfesion 
check unaOceroProfesion for 9
//una forma de corregir es agregar un fact para arreglar esto o cambiar el in por un exteds
--Conclusion: actualmente se permite que una persona tenga mas de una profesion

--Objetivo: validar  que por persona tengan un unico dni
run masDeUnaPersonaConElMismoDNI { #Persona.dni > 1 }
--Conclusion: se encuentran personas que tienen el mismo dni y esto no deberia pasar
//this/Persona<:dni={Persona$0->DNI$1, Persona$1->DNI$0, Persona$2->DNI$1}
