sig Candidato { }
one sig Alejo, Luca, Carlos, David extends Candidato { } //el enunciado permite modificar la asignatura ya que no dice nada de no poder hacerlo
one sig Maria { alto : set Candidato, moreno : set Candidato, buenmozo : set Candidato }

fact {#alto = 3 and #moreno = 2 and #buenmozo = 1 and #Candidato = 4} 
fact {all c: Candidato | (c in Maria.alto) or (c in Maria.moreno) or (c in Maria.buenmozo)}
fact {(Alejo in Maria.moreno and Luca in Maria.moreno) or (Alejo !in Maria.moreno and Luca !in Maria.moreno) }
fact {Luca in Maria.alto and Carlos in Maria.alto}
fact {(Carlos in Maria.alto and David !in Maria.alto) or (David in Maria.alto and Carlos !in Maria.alto)}
// el modelo muestra que solo existen 4  candidatos, Alejo, Luca, Carlos y David y que Maria
// se relaciona con candidato por alto, moreno y buen mozo, lo que quiere hacer es que los candidatos se generen bien
//se generan un mismo candidatos que se relacionen con distintos nombres

run cualEsElMejorCandidato {some c: Candidato | (c in Maria.alto) and (c in Maria.moreno) and (c in Maria.buenmozo)} for 4



