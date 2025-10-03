/* ------ Modelos basico ----------- */

sig Libro { 
       			paginas: some Pagina,
                    	primeraPagina: one Pagina,
			marcador: lone MarcadorLibro
}
sig MarcadorLibro { marca: Pagina }

sig Pagina { sigPagina: lone Pagina }

/* ----- Detalles estaticos ------- */
//p.(*sigPagina) me devuelve todas las paginas siguientes incluyendo la pagina
fact{all p: Pagina | p.sigPagina!= p.(*sigPagina)} -- la pagina siguiente de una pagina no puede ser ella misma
fact{all p: Pagina | some l:Libro | p in l.paginas} -- no hay paginas sueltas

--Objetivo: -- solo hay una pagina que no tiene siguiente (solo hay una ultima pagina)
fact { all l: Libro | one p: Pagina | no p.sigPagina and p in l.paginas}
--Objetivo: -- las paginas alcanzables desde la primer pagina son todas la paginas del libro
fact { all l: Libro | (l.primeraPagina).^sigPagina= (l.paginas - l.primeraPagina) }
--Objetivo: -- los libros no comparten paginas
//fact { all disj l1, l2: Libro | l1.paginas&l2.paginas = none}
--Observacion: este fact es razonable pero debemos comentarlo porque bloquea la dinamica con la estrategia nuevo atomo
/* --- Predicados Auxiliares ------ */

pred NoesUltimaPagina[p:Pagina]{ one ps: Pagina | p.sigPagina=ps}


/* --- Predicados de cambio -------- */
--Objetivo: cambiar la relacion del libro y el marcador, el marcador no cambia cambia el libro
pred ColocarUnMarcador [ li, lf: Libro, m: MarcadorLibro ] {
--precondicion
	no li.marcador and --- li no tiene marcador
	m.marca in li.paginas and --- la pagina pertenesca a li
--poscondicion
	lf.marcador = m and --- que el marcador final sea m
--condicion de marco
	lf.paginas = li.paginas and --- que lf y li tengan las mismas paginas
	lf.primeraPagina = li.primeraPagina --- que lf y li tengan la misma primer pagina
}
-- Objetivo: lo mismo de arriba pero sin pasar marcador
pred ColocarUnMarcador2 [ li, lf: Libro ] {
	some m: MarcadorLibro |
--precondicion
	no li.marcador and --- li no tiene marcador
	m.marca in li.paginas and --- la pagina pertenesca a li
--poscondicion
	lf.marcador = m and --- que el marcador final sea m
--condicion de marco
	lf.paginas = li.paginas and --- que lf y li tengan las mismas paginas
	lf.primeraPagina = li.primeraPagina --- que lf y li tengan la misma primer pagina
}
/*--- Comandos de verificacion-validacion estaticos---*/

--Objetivo: comprobar si hay un libro sin ultima pagina
run libroSinUltimaPagina {some l: Libro | all p: l.paginas | some p.sigPagina } for 5
--Conclusion: el analizador no encuentra instancias
run { one Libro and #Pagina = 5 } for 6

-- comando exito (el objetivo es que el predicado se satisfaga)

-- Proposito: controlar que se agregue un marcador que este vinculado a la primer pagina del libro
run agregarMarcadorEn1pag { some l1, l2: Libro, ma: MarcadorLibro | ColocarUnMarcador [l1, l2, ma] and 
												ma.marca = l1.primeraPagina} for 5
-- Conclusion: el analizador muestra en la primer instancia un libro con una sola pagina. El atomo libro3 no tiene marcador,
-- el atomo2 tiene un marcador a esa unica pagina

-- Proposito: controlar que se agregue un marcador que este vinculado a alguna pagina del libro
run agregarMarcadorEnAlgunaPagina{ some l1, l2: Libro, ma: MarcadorLibro | ColocarUnMarcador [l1, l2, ma] and 
													ma.marca = l1.paginas} for 5
-- Conclusion: ???

-- comando no exito (el objetivo es que el predicado no se satisfaga)

-- Proposito: se busca agregar un marcador a un libro que ya tiene un marcador
run agregarAUnLibroConMarcadores { some l1, l2: Libro, ma: MarcadorLibro | ColocarUnMarcador [l1, l2, ma] and 
		   											  some l1.marcador } for 7
-- Conclusion: no se generaron nstancias

-- Proposito: 
run agregarUnMarcadorQueReferenciaUnaPaginaNoDelLibro { some l1, l2: Libro, ma: MarcadorLibro | ColocarUnMarcador [l1, l2, ma] and 
		   											  				 ma.marca ! in l1.paginas } for 7
-- Conclusion: 


