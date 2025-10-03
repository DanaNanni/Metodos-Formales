sig Hombre { afeita: set Hombre }
one sig Barbero extends Hombre {}
fact { Barbero.afeita = {h: Hombre | h in h.afeita} }

--Cosas a corregir:
-- solo el barbero puede afeitar a los hombres que no se afeitan a si mismos
fact { all h: Hombre | h ! in afeita[h] }
fact { all h: Hombre - Barbero | no h.afeita }

--Objetivo: verificar si se cumple la sentencia 
-- “en una villa en la cual el barbero afeita a cada hombre que no se afeita a sı mismo, ¿quien afeita al barbero? ”
run hayAlgunoQueNoCumpleLaSentencia { some h: Hombre | h !in Hombre.afeita and h in Barbero } for 5
-- Conclusion: al generar instancias  se genera una instancia donde nadie afeia a barbero, pero hay otros hombres que afeitan hombres.
/**
this/Hombre={Barbero$0, Hombre$0, Hombre$1, Hombre$2}
this/Hombre<:afeita={Barbero$0->Hombre$2, Hombre$2->Hombre$0, Hombre$2->Hombre$1, Hombre$2->Hombre$2}
this/Barbero={Barbero$0}
skolem $hayAlgunoQueNoCumpleLaSentencia_h={Barbero$0}
*/
--Conclusion al agregar el fact: ya no se genera instancias ya que si el barbero es hombre no se puede afeitar a si mismo ya que al ser barbero y solo
-- poder afeitar a hombres que no se afeitan a si mismos el no puede afeitarse

