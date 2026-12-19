import ReciprocalSums.Descent.QuadraticPairs.Face
import ReciprocalSums.Descent.QuadraticPairs.Signal

/-! Recover the exact primitive vector of the measured shell. No prior choice of
the Fourier coefficients of the ramified line is used. In particular only
the FOLD, not an individual coordinate, is identified with the input table. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2350000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer Filter Finset
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver CM CM.AxisPair CM.AxisPair.Solving
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
local notation "A" => PadicAlgCl 2
local notation "C" => ℂ_[2]
variable {V:Type} [CommRing V] [Algebra O V] {e n h:ℕ}
  {J I B:Type} [Fintype J] [AddCommGroup I] [AddCommGroup B]
  {s:G→I} {t:G→B} {a:I→V} {b:B→V} {r:I} {R:B}
  {m:ℚ} {Z:Points (m:C)→+C} {f:G} {x:L} {g:ZMod (2^n)→G} {ζ:A}
  {q:ZMod (2^n)→+B} {d:B}

namespace Shell

def rows (q:ZMod (2^n)→+B) (p:B→O) (t:ZMod (2^n)) (i:B):O:=
  p (i-q t)

def bands (q:ZMod (2^n)→+B) (R:B) (p:B→O) (t:ZMod (2^n)) (i:B):O:=
  rows q p t i-rows q p t (i+R)

lemma recover {p:B→O} {P:B→Geom (m:k)}
    (hp:Rebuilt m Z P g ζ q f x h d p) :
    CloudLog m g ζ Z f x h d P (rows q p):=by
  intro i
  rw [view_cloud,←hp i,rebuilt]
  refine sum_congr rfl fun j _=>?_
  rw [mul_comm,betaRow]
  have hw : weave f x (2^h) d (fun u=>(rows q p j u:k)) i =
      weave f x (2^h) d (fun u=>(p u:k)) (i-q j):=by
    unfold weave rows
    congr 1
    funext y
    exact congrArg (fun u=>(p u:k)) (show i-y•d-q j=i-q j-y•d by abel)
  rw [hw]

lemma spectrum [Fintype B] (q:ZMod (2^n)→+B) (p:B→O) (R:B)
    (hy:q (Dyadic.digit n (Tate.flip n))=R) (hR:R+R=0) (hb:∀i,b (i+R)= -b i) :
    signal b (bands q R p)=4*(∑i,p i • b i):=by
  have hmove:(∑i,p (i+R) • b i)= -(∑i,p i • b i):=by
    conv_lhs=>rw [←Equiv.sum_comp (Equiv.addRight R)]
    rw [←sum_neg_distrib]
    exact sum_congr rfl fun i _=>by rw [Equiv.coe_addRight,add_assoc i R R,hR,add_zero,hb,smul_neg]
  have step (i:B) : ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.principal (bands q R p) i =
      (p i-p (i+R))-(p (i+R)-p i):=by
    rw [ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator.principal,bands,bands,rows,rows,rows,rows,hy,map_zero,
      sub_zero,sub_zero,add_sub_cancel_right,sub_eq_add_neg i R,show -R=R from neg_eq_of_add_eq_zero_left hR]
  unfold signal
  simp only [step,sub_smul,sum_sub_distrib]
  rw [hmove]
  ring

theorem actual {p:B→O} {P:B→Geom (m:k)} (Y:Board (m:k) t e)
    (hy:∀i,(2:ℕ)^e • Y.val i=P i)
    (hp:Rebuilt m Z P g ζ q f x h d p) (R:B) :
    CloudLog m g ζ Z f x h d (fun i=>(2:ℕ)^e • (Board.cut Y R).val i) (bands q R p):=by
  have hh:=recover hp
  intro i
  have hw (j:ZMod (2^n)) :
      weave f x (2^h) d (fun u=>(bands q R p j u:k)) i =
        weave f x (2^h) d (fun u=>(rows q p j u:k)) i -
        weave f x (2^h) d (fun u=>(rows q p j u:k)) (i+R):=by
    simp only [weave,cluster,bands,PadicInt.coe_sub,map_sub,mul_sub,
      Finset.sum_sub_distrib,show ∀z:B,i-z+R=i+R-z from by intro;abel]
  have hD:(2:ℕ)^e • (Board.cut Y R).val i=P i-P (i+R):=by
    change (2:ℕ)^e • (Y.val i-Y.val (i+R))=_
    rw [smul_sub,hy,hy]
  simp only [hD,map_sub,←hh i,←hh (i+R)]
  simp only [view_cloud,hw,map_sub,sub_mul,Finset.sum_sub_distrib]

variable [Fintype I] [Fintype B]
theorem same (M:Dial J V) (π:I→+B) (ht:∀g,π (s g)=t g)
    (hc:∀i,(2:V)^e∣a i-b (π i)) (D:Board (m:k) s e) (r:I) (R:B)
    (hr:r+r=0) (hR:R+R=0) (ha:∀i,a (i+r)= -a i) (hb:∀i,b (i+R)= -b i)
    {p:B→O} {P:B→Geom (m:k)}
    (hp:Rebuilt m Z P g ζ q f x h d p)
    (hp':LocalDiff e (Tr π _ ((2:ℕ)^n • ((2:ℕ)^(n+2) •
      (fun i=>(2:ℕ)^e • D.val i-(2:ℕ)^e • D.val (i+r))))) P t) :
    ∃Y:Board (m:k) t e, (∀i,Y.val (i-R)= -Y.val i) ∧
      CloudLog m g ζ Z f x h d (fun i=>(2:ℕ)^e • Y.val i) (bands q R p) ∧
      ∀v,M.source b v Y=(2:ℕ)^(n+(n+2)+2) • M.source a v D:=by
  let E:Board (m:k) s e:=(2:ℕ)^n • ((2:ℕ)^(n+2) • Board.cut D r)
  have he:(2:ℕ)^e • E.val=(2:ℕ)^n • ((2:ℕ)^(n+2) •
      (fun i=>(2:ℕ)^e • D.val i-(2:ℕ)^e • D.val (i+r))):=by
    funext i
    change (2:ℕ)^e • ((2:ℕ)^n • ((2:ℕ)^(n+2) • (D.val i-D.val (i+r))))=_
    rw [smul_comm ((2:ℕ)^e) ((2:ℕ)^n),smul_comm ((2:ℕ)^e) ((2:ℕ)^(n+2)),smul_sub]
    rfl
  obtain ⟨Q,hQ,hQQ⟩:=Board.shrink π ht E (P:=P) (by rw [he];exact hp')
  refine ⟨Board.cut Q R,Board.cut_anti Q hR,actual Q hQ hp R,fun v=>?_⟩
  rw [M.source_cut Q R hR hb,M.source_pile π hc E Q hQQ v]
  change (2:ℕ) • (M.issue a v ((2:ℕ)^n • ((2:ℕ)^(n+2) • Board.cut D r)))=_
  rw [map_nsmul,map_nsmul,show M.issue a v (Board.cut D r)=_ from M.source_cut D r hr ha v,
    ←mul_smul,←mul_smul,←mul_smul]
  congr 1
  ring

end Shell
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
