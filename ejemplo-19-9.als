open util/ordering[EstadoSem] as orSem

sig Semaforo {}
abstract sig Color {}
one sig Rojo, Amarillo, Verde extends Color {}

sig EstadoSem {situacion: Semaforo -> one Color } -- (EstadoSem, Semaforo, Color)

------------ Definiciones de nuestra maquina de estados ----------------

-------------Como estado inicial---------------sentado en la esquina pensando como fui tan gil turururru

fact {#Semaforo = 2} -- es una restriccion estatica, no se van a crear nunca mas o menos de 2 semaforos 


--distintas maneras de definir el inicio de mi estado inicial
pred init [e: EstadoSem] {
	one e.situacion.Rojo and
	one e.situacion.Verde
}

pred init2 [e: EstadoSem] {
	some disj sem1, sem2: Semaforo | e.situacion[sem1] = Rojo and 
						  sem2.(e.situacion) = Verde
}

fact estadoInicial {init [orSem/first]}

-- detalles sobre estado valido(invarianes/restricciones) //tambien se puede escribir de distintas maneras como en el anterior

fact estadoValido {all e: EstadoSem | 
			(#e.situacion.Rojo < 2 or 
			(#e.situacion.Verde = 1 and #e.situacion.Rojo = 1) )
		//	and (
		}

-- Operaciones de Cambio

fun secuenciaColor[]: Color -> Color {
	(Rojo -> Verde) + (Verde -> Amarillo) + (Amarillo->Rojo) + Color<:iden //esto es para tener una relacion verde verde, rojo rojo, amarillo amarillo
}

pred cambioDeLuz [s1,s2: EstadoSem] {
	all sem: Semaforo | 
	sem.(s1.situacion) -> sem.(s2.situacion) in secuenciaColor[]
}

--vinculo entre los estados
fact traces {
	all e1:EstadoSem-orSem/last |// todos los estados menos el ultimos
	let e2 = e1.next |//es recomendable hacerlo para poner nombre a un atomo, en este caso llamo e2 al atomo siguiente a e1, es para no poner e1.next a cada rato
	cambioDeLuz[e1,e2]
}

--Comandos de validacion

run {#Semaforo = 2} for 3 but 10 EstadoSem

run { some e: EstadoSem, sem: Semaforo | sem.(e.situacion) = Amarillo }

run { some sem: Semaforo | sem.(orSem/last.situacion) = Amarillo }

run { some sem1, sem2 : Semaforo | sem1.(orSem/last.situacion) = Amarillo and 
						  sem2.(orSem/last.situacion)=Verde
}
