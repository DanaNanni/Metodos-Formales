sig T {}
sig U {}

sig S {r: some T}

assert nose {some S}
check nose for 3

run Tnoseusantodos { S.r !=T}
run Tnoseusantodos2 {some t:T | t !in S.r}

assert esTotal {r.T=S }
check esTotal for 10
