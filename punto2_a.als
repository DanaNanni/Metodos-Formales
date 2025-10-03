abstract sig Target {} 
abstract sig Name extends Target { addressBook: some Target } 
sig Alias extends Name {} 
sig Group extends Name {} 
sig Addr extends Target {}

//Target = {(Addr0), (Addr1), (Addr2), (Alias0), (Alias1), (Group0)}
//Name = {(Alias0), (Alias1), (Group0)}
//Alias = {(Alias0), (Alias1)}
//Group = {(Group0)}
//Addr = {(Addr0), (Addr1), (Addr2)}
//addressBook = {(Alias0,Addr0), (Alias0,Addr1), (Alias0,Addr2), (Alias0,Alias0),
//(Alias0,Alias1), (Alias0,Group0), (Alias1,Addr0), (Alias1,Addr1), (Alias1,Addr2),
//(Alias1,Alias0), (Alias1,Alias1), (Alias1,Group0), (Group0,Addr0), (Group0,Addr1),
//(Group0,Addr2), (Group0,Alias0), (Group0,Alias1), (Group0,Group0)}

//Defina un comando run en Alloy con las restricciones necesarias para generar la siguiente
//instancia del modelo

run conjuntos { #Alias=2 #Group=1 #Addr=3 all n: Name, t: Target | n->t in addressBook } for 6

