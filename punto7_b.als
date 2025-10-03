sig Habitante { afeita: set Hombre }
sig Hombre, Mujer extends Habitante {}
some sig Barbero in Habitante {} //C) agrego un some para que no todos los habitantes sean barberos y que no solo tenga un barbero
//fact { Barbero.afeita = {h: Hombre | h in h.afeita} }

fact { Barbero in Mujer + Hombre }

-- Objetivo para que el barbero sea el unico en afeitar a un hombre que no se afeita a si mismo
fact { all h: Hombre | h not in afeita[h] }
fact { all h: Habitante - Barbero | no h.afeita }

-- Objetivo: generar instancias para ver el comportamiento del modelo
run {} for 5
--Conclusion aun faltan agregar facts para limitar a los barberos

-- Objetivo: quiero ver si ahora si se generan instancias donde alguien afeite al barbero
run HayAlguienQueAfeiteAlBarbero { some b: Barbero | b in afeita[Barbero] } for 5
--Conclusion para el B: como no puede haber mas de un barbero, nadie afeita a barbero.
--si hubiera solo un barbero, nadie puede afeitar al barbero

-- Conclusion para el C: solo una mujer puede afeitar a un hombre que no se afeita a si mismo (el barbero) ya que ella no se afeita
/**
this/Habitante={Hombre$0, Mujer$0}
this/Habitante<:afeita={Mujer$0->Hombre$0}
this/Hombre={Hombre$0}
this/Mujer={Mujer$0}
this/Barbero={Hombre$0, Mujer$0}
skolem $HayAlguienQueAfeiteAlBarbero_b={Hombre$0}
*/
//Si se mantiene la restricci´on de que hay un solo barbero en la villa, ¿qu´e es posible asegurar sobre el barbero? 
//Justifique su respuesta con el analizador mediante el uso de una aserci´on.
