sig Bicicleta { rod: one Rodado, mod: some ModuloCambios }
sig BMX, Playera, MountainBike extends Bicicleta {} 
abstract sig Rodado {} 
one sig Chico, Mediano, Grande in Rodado {} 
abstract sig ModuloCambios {} 
one sig Tres, Seis, Doce extends ModuloCambios {}

--solo hay rodado chico, mediano y grande
fact { Rodado in Chico + Mediano + Grande }

--solo hay bici de BMX, Playera y MountainBike
fact { Bicicleta in BMX + Playera + MountainBike }

--Objetivo: verificar que cada bici tenga un rodado, chico, mediano o grande
run HayUnaBiciConMasDeUnRodado { some b: Bicicleta | #b.rod>1 and #b.rod != 0 }
--Conclusion: en primera instancia parece que se cumple que cada bici tenga un rodado

--Objetivo: verificar que solo hay rodados chico, mediano y grande.
run HayOtroRodado { some r: Rodado | r not in Chico + Mediano + Grande }
--Conclusion: se generan instancias rodado que no son chico mediano o grande 

--Objetivo: verificar que cada bici tenga sea BMX playera o mauntainBike
run HayUnaBiciDeOtroTipo { some b: Bicicleta | b not in BMX + Playera + MountainBike }
