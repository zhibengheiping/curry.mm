$( $t
htmltitle "Curried Math";

althtmldef "Expr" as "<FONT COLOR=gray>&#x1D5A4;&#x1D5D1;&#x1D5C9;&#x1D5CB;</FONT> ";
althtmldef "(" as "(";
althtmldef ")" as ")";
althtmldef "f" as "<FONT COLOR=red>&#x1D453;</FONT>";
althtmldef "x" as "<FONT COLOR=red>&#x1D465;</FONT>";
althtmldef "->" as "&rarr;";
althtmldef "|-" as "<FONT COLOR=gray>&#8866;</FONT> ";
althtmldef "var-P" as "<FONT COLOR=blue>&#x1D443;</FONT>";
althtmldef "var-Q" as "<FONT COLOR=blue>&#x1D444;</FONT>";
althtmldef "var-R" as "<FONT COLOR=blue>&#x1D445;</FONT>";

althtmldef "=" as "=";
althtmldef "g" as "<FONT COLOR=red>&#x1D454;</FONT>";
althtmldef "y" as "<FONT COLOR=red>&#x1D466;</FONT>";
althtmldef "z" as "<FONT COLOR=red>&#x1D467;</FONT>";
althtmldef "K" as "&#x1D472;";
althtmldef "S" as "&#x1D47A;";
althtmldef "I" as "&#x1D470;";
althtmldef "B" as "&#x1D469;";
althtmldef "C" as "&#x1D46A;";
althtmldef "W" as "&#x1D47E;";
althtmldef "T" as "&#x1D47B;";

althtmldef "Phi" as "&#x1D731;";
althtmldef "Psi" as "&#x1D733;";

althtmldef "A." as "&forall;";
$)

$c Expr ( ) $.
$v f x $.
e-f $f Expr f $.
e-x $f Expr x $.

$(
##############
  Curried form
##############
$)

$( Application $)
e-app $a Expr f ( x ) $.

$(
#####################
  Propositional Logic
#####################
$)

$c -> $.
$( Implication $)
e-imp $a Expr -> $.

$c |- $.
$v var-P var-Q var-R $.
e-var-P $f Expr var-P $.
e-var-Q $f Expr var-Q $.
e-var-R $f Expr var-R $.

${
maj $e |- -> ( var-P ) ( var-Q ) $.
min $e |- var-P $.
$( Rule of Modus Ponens $)
ax-mp $a |- var-Q $.
$}

$( Principle of Simplication

`var-P -> ( var-Q -> var-P )` $)
ax-simp $a |- -> ( var-P ) ( -> ( var-Q ) ( var-P ) ) $.

$( Axiom distribution

`( ( var-P -> ( var-Q -> var-R ) ) -> ( ( var-P -> var-Q ) -> ( var-P -> var-R ) )` $)
ax-dist $a |- -> ( -> ( var-P ) ( -> ( var-Q ) ( var-R ) ) ) ( -> ( -> ( var-P ) ( var-Q ) ) ( -> ( var-P ) ( var-R ) ) ) $.

$( Prove ~imp-refl $)
prf-imp-refl $p |- -> ( var-P ) ( var-P ) $=
  ( e-imp e-app ax-dist ax-simp ax-mp ) BACZGACZCZHGBHCACCBICHCAHADAHEFAAEF $.

$( Implication is reflexive

`var-P -> var-P` $)
imp-refl $p |- -> ( var-P ) ( var-P ) $=
  ( prf-imp-refl ) AB $.

$( Prove ~syll $)
prf-syll $p |- -> ( -> ( var-Q ) ( var-R ) ) ( -> ( -> ( var-P ) ( var-Q ) ) ( -> ( var-P ) ( var-R ) ) ) $=
  ( e-imp e-app ax-dist ax-simp ax-mp ) DDBECEZEZDAEZIEZEZJDKBEEKCEEZEZJDLENEZE
  ZDMEOEILNFPQPIGABCFHHIAGH $.

$( Principle of the Syllogism

`( var-Q -> var-R ) -> ( ( var-P -> var-Q ) -> ( var-P -> var-R ) )` $)
syll $p |- -> ( -> ( var-Q ) ( var-R ) ) ( -> ( -> ( var-P ) ( var-Q ) ) ( -> ( var-P ) ( var-R ) ) )  $=
  ( prf-syll ) ABCD $.

$( Prove ~comm $)
prf-comm $p |- -> ( -> ( var-P ) ( -> ( var-Q ) ( var-R ) ) ) ( -> ( var-Q ) ( -> ( var-P ) ( var-R ) ) ) $=
  ( e-imp e-app ax-dist syll ax-mp ax-simp ) DDAEZDBEZCEEZEZKJBEZEZEZMKJCEZEZEZ
  MDOEREZEZDPESELORFMDNEQEZEZUADUBETEDUCEUAELUBTGBNQGHABCFHHOPOLIBAIHH $.

$( Commutative Principle

`( var-P -> ( var-Q -> var-R ) ) -> ( var-Q -> ( var-P -> var-R ) )`  $)
comm $p |- -> ( -> ( var-P ) ( -> ( var-Q ) ( var-R ) ) ) ( -> ( var-Q ) ( -> ( var-P ) ( var-R ) ) ) $=
  ( prf-comm ) ABCD $.

$( Prove ~imp-trans $)
prf-imp-trans $p |- -> ( -> ( var-P ) ( var-Q ) ) ( -> ( -> ( var-Q ) ( var-R ) ) ( -> ( var-P ) ( var-R ) ) ) $=
  ( e-imp e-app comm syll ax-mp ) DDBECEZEZDDAEZBEZEZKCEZEEMJNEEILNFABCGH $.

$( Implication is transitive

`( var-P -> var-Q ) -> ( ( var-Q -> var-R ) -> ( var-P -> var-R ) )` $)
imp-trans $p |- -> ( -> ( var-P ) ( var-Q ) ) ( -> ( -> ( var-Q ) ( var-R ) ) ( -> ( var-P ) ( var-R ) ) ) $=
  ( prf-imp-trans ) ABCD $.

$( Peirce's Law

`( ( var-P -> var-Q ) -> var-P ) -> var-P` $)
ax-peirce $a |- -> ( -> ( -> ( var-P ) ( var-Q ) ) ( var-P ) ) ( var-P ) $.

$(
##########
  Equility
##########
$)

$c = $.
$( Equal $)
e-eq $a Expr = $.
$v g y z $.
e-g $f Expr g $.
e-y $f Expr y $.
e-z $f Expr z $.

$( `x = x` $)
ax-eq-refl $a |- = ( x ) ( x ) $.

$( `( f = g ) -> ( ( x = y ) -> ( f ( y ) = g ( x ) ) )` $)
ax-eq-cong $a |- -> ( = ( f ) ( g ) ) ( -> ( = ( x ) ( y ) ) ( = ( f ( y ) ) ( g ( x ) ) ) ) $.

$( `( x = y ) -> ( x -> y )` $)
ax-transport $a |- -> ( = ( x ) ( y ) ) ( -> ( x ) ( y ) ) $.

$( Prove ~eq-comm $)
prf-eq-comm $p |- -> ( = ( x ) ( y ) ) ( = ( y ) ( x ) ) $=
  ( e-eq e-app e-imp comm imp-trans ax-eq-cong ax-eq-refl ax-mp ax-transport )
  CBDZBDZECADBDZDZLADZDZOEMDZPDZDZRQDNMPFECMDPDZDSDZTOUADZEUBDTDNUASGCLDLDUCLAL
  BHLIJJMPKJJBIJ $.

$( Equality is commutative

`( x = y ) -> ( y = x )` $)
eq-comm $p |- -> ( = ( x ) ( y ) ) ( = ( y ) ( x ) ) $=
  ( prf-eq-comm ) ABC $.

$( Prove ~eq-trans $)
prf-eq-trans $p |- -> ( = ( x ) ( y ) ) ( -> ( = ( y ) ( z ) ) ( = ( x ) ( z ) ) ) $=
  ( e-imp e-eq e-app imp-trans eq-comm ax-mp ax-eq-cong ax-eq-refl ax-transport
  comm ) DEBFCFZFZDEAFZBFZFZPCFZFZFZROSFFNQSMDECFBFZFZTFZUAOUBFDUDFUAFNUBTGBCHI
  DEQFSFZFTFZUDUCUEFZDUFFUDFUBUETGEPFPFUGPCPBJPKIIQSLIII $.

$( Equility is transitive

`( x = y ) -> ( ( y = z ) -> ( x = z ) )` $)
eq-trans $p |- -> ( = ( x ) ( y ) ) ( -> ( = ( y ) ( z ) ) ( = ( x ) ( z ) ) ) $=
  ( prf-eq-trans ) ABCD $.


$(
############
  Combinator
############
$)

$c K $.
$( ~df-K $)
e-K $a Expr K $.
$( `K ( x ) ( y ) = x` $)
df-K $a |- = ( K ( x ) ( y ) ) ( x ) $.

$c S $.
$( ~df-S $)
e-S $a Expr S $.
$( `S ( x ) ( y ) ( z ) = ( x ( z ) ( y ( z ) ) )` $)
df-S $a |- = ( S ( x ) ( y ) ( z ) ) ( x ( z ) ( y ( z ) ) ) $.

$c I $.
$( ~df-I $)
e-I $a Expr I $.
$( `I = S ( K ) ( K )` $)
df-I $a |- = ( I ) ( S ( K ) ( K ) ) $.

$( Prove ~app-I  $)
prf-app-I $p |- = ( I ( x ) ) ( x ) $=
  ( e-eq e-S e-K e-app e-I e-imp eq-trans ax-eq-cong df-I ax-mp ax-eq-refl df-S
  df-K ) BCDEDEZAEZEZAEZBFAEZEZAEZTPEZGREUAESPAHBAEAEZUBBFEOEGUCEUBEFAOAIJKALKK
  BDAEZUDEZEAEZRQUEEGUFEREPUEAHDDAMKAUDNKK $.

$( `I ( x ) = x` $)
app-I $p |- = ( I ( x ) ) ( x ) $=
  ( prf-app-I ) AB $.

$c B $.
$( ~df-B $)
e-B $a Expr B $.

$( `B = S ( K ( S ) ) ( K )` $)
df-B $a |- = ( B ) ( S ( K ( S ) ) ( K ) ) $.
$( Prove ~app-B  $)
prf-app-B $p |- = ( B ( x ) ( y ) ( z ) ) ( x ( y ( z ) ) ) $=
  ( e-eq e-S e-K e-app e-B e-imp eq-trans ax-eq-cong df-B ax-mp ax-eq-refl df-S
  df-K ) DEFEGZGFGZAGZBGZCGZGZABCGZGZGZDHAGZBGZCGZGZUDGZUIUAGZIUEGUJGUHUAUDJDCG
  CGZUKDUGGTGZIULGZUKGUGCTCKDBGBGZUMDUFGSGZIUOGZUMGUFBSBKDAGAGZUPDHGRGIURGUPGHA
  RAKLMANMMBNZMMCNZMMDQAGZFAGZGZBGZCGZGZUDGZUEUBVEGZIVGGUEGUAVEUDJULVHDTGVDGZUN
  VHGTCVDCKUOVIDSGVCGUQVIGSBVCBKQFAOMUSMMUTMMDEVBGZBGZCGZGZUDGZVGVFVLGZIVNGVGGV
  EVLUDJULVODVDGVKGZUNVOGVDCVKCKUOVPDVCGVJGZUQVPGVCBVJBKDVBGVBGZVQDVAGEGIVRGVQG
  VAVBEVBKEAPMVBNMMUSMMUTMMDVBCGZUCGZGUDGZVNVMVTGIWAGVNGVLVTUDJVBBCOMDUCGUCGZWA
  DVSGAGIWBGWAGVSUCAUCKACPMUCNMMMMM $.

$( `B ( x ) ( y ) ( z ) = x ( y ( z ) )` $)
app-B $p |- = ( B ( x ) ( y ) ( z ) ) ( x ( y ( z ) ) ) $=
  ( prf-app-B ) ABCD $.

$c C $.
$( ~df-C $)
e-C $a Expr C $.

df-C $a |- = ( C ) ( S ( S ( K ( B ) ) ( S ) ) ( K ( K ) ) ) $.

app-C $p |- = ( C ( x ) ( y ) ( z ) ) ( x ( z ) ( y ) ) $= ? $.

$c W $.
$( ~df-W $)
e-W $a Expr W $.

df-W $a |- = ( W ) ( S ( S ( K ( S ) ) ( I ) ) ( K ( I ) ) ) $.

app-W $p |- = ( W ( x ) ( y ) ) ( x ( y ) ( y ) )  $= ? $.

$c T $.
$( ~df-T $)
e-T $a Expr T $.

df-T $a |- = ( T ) ( C ( I ) ) $.

app-T $p |- = ( T ( x ) ( y ) ) ( y ( x ) ) $= ? $.

$c Phi $.
$( ~df-Phi $)
e-Phi $a Expr Phi $.

df-Phi $a |- = ( Phi ) ( B ( B ( S ) ) ( B ) ) $.

app-Phi $p |- = ( Phi ( f ) ( x ) ( y ) ( z ) ) ( f ( x ( z ) ) ( y ( z ) ) ) $= ? $.

$c Psi $.
$( ~df-Psi $)
e-Psi $a Expr Psi $.

df-Psi $a |- = ( Psi ) ( S ( B ( B ( B ( K ) ) ) ( B ) ) ( K ( I ) ) ) $.

app-Psi $p |- = ( Psi ( f ) ( g ) ( x ) ( y ) ) ( f ( g ( x ) ) ( g ( y ) ) ) $= ? $.

$(
#################
  Predicate Logic
#################
$)

$c A. $.
$( forall $)
e-forall $a Expr A. $.

$( $)
ax-inst $a |- -> ( A. ( var-P ) ) ( var-P ( x ) ) $.

$( $)
ax-gen $a |- -> ( var-P ) ( A. ( K ( var-P ) ) ) $.

ax-forall-dist $a |- -> ( A. ( Phi ( -> ) ( var-P ) ( var-Q ) ) ) ( -> ( A. var-P ) ( A. var-Q ) ) $.
