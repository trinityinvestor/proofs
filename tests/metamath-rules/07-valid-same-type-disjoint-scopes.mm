$( Original regression file for Metamath source rules $)
$c term wff |- 0 $.
$v x y $.
fx $f term x $.
fy $f term y $.
ax-zero $a term 0 $.
ax-x $a |- x $.
${
  hyp $e |- x $.
  ax-hyp $a |- x $.
$}
th-zero $p term 0 $= ax-zero $.
${ $v u $. u1 $f term u $. ax-u1 $a |- u $. $}
${ $v u $. u2 $f term u $. ax-u2 $a |- u $. $}
