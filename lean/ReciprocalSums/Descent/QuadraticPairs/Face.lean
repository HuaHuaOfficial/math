import ReciprocalSums.Descent.QuadraticPairs.Source
import ReciprocalSums.Descent.SplitPrimes.Shorten
import ReciprocalSums.Descent.SplitPrimes.Resident
import ReciprocalSums.DescentCohomology.CTBoarding

/-! Finite projection of the genuine roots. We subtract the given local
difference before taking moments. This identifies the *cochains*, not
merely their quotient classes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Duo
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.OddBound ReciprocalSums.DescentCohomology.Bank ReciprocalSums.Selmer Filter ReciprocalSums.WeilPairing Finset
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves.Center.Receiver CM CM.AxisPair CM.AxisPair.Solving
open scoped Classical Topology ReciprocalSums.DescentCohomology.Bank
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {V:Type} [CommRing V] [Algebra O V] {e n h:ℕ}
  {J I B:Type} [Fintype J] [AddCommGroup I] [AddCommGroup B]
  {s:G→I} {t:G→B} {a:I→V} {b:B→V} {u:k} {m:ℚ}

namespace Board
def roll (D:Board u s e) (r:I) : Board u s e:=
  ⟨fun i=>D.val (i+r),by
    intro g i
    change (2:ℕ)^e • (act u g (D.val (i-s g+r))-D.val (i+r))=0
    rw [show i-s g+r=i+r-s g by abel]
    exact D.property g (i+r)⟩

lemma flux_roll (D:Board u s e) (r:I) (g:G) (i:I) :
    flux (roll D r) g i=flux D g (i+r):=by
  apply Subtype.ext
  change act u g (D.val (i-s g+r))-D.val (i+r)=act u g (D.val (i+r-s g))-D.val (i+r)
  rw [show i-s g+r=i+r-s g by abel]

def cut (D:Board u s e) (r:I) : Board u s e:=D-roll D r

lemma cut_anti (D:Board u s e) {r:I} (hr:r+r=0) (i:I) :
    (cut D r).val (i-r)= -(cut D r).val i:=by
  change D.val (i-r)-D.val (i-r+r)= -(D.val i-D.val (i+r))
  rw [sub_add_cancel,neg_sub,sub_eq_add_neg i r,show -r=r from neg_eq_of_add_eq_zero_left hr]

lemma flux_eq (p:I→+B) [Fintype I] (ht:∀g,p (s g)=t g)
    (D:Board u s e) (g:G) (i:B) :
    shifted u t (Tr p _ D.val) g i=Tr p _ (shifted u s D.val g) i:=by
  change actHom u g (Tr p _ D.val (i-t g))-Tr p _ D.val i=_
  rw [←ht,←Tr_move,Tr_map]
  rw [show shifted u s D.val g=(fun j=>actHom u g (D.val (j-s g)))-D.val from rfl,
    map_sub,Pi.sub_apply]

theorem shrink [Fintype I] (p:I→+B) (ht:∀g,p (s g)=t g)
    (D:Board (m:k) s e) {P:B→Geom (m:k)}
    (hp:LocalDiff e (Tr p _ ((2:ℕ)^e • D.val)) P t) :
    ∃Y:Board (m:k) t e, (∀i,(2:ℕ)^e • Y.val i=P i) ∧
      ∀g,flux Y g=Tr p _ (flux D g):=by
  obtain ⟨U,hu,hmove⟩:=hp
  let y:=Tr p _ D.val-U
  have hy (i:B):(2:ℕ)^e • y i=P i:=by
    have h:=hu i
    rw [map_nsmul,Pi.smul_apply] at h
    rw [show y i=Tr p _ D.val i-U i from rfl,smul_sub,h,sub_sub_cancel]
  have hf (g:G) (i:B):shifted (m:k) t y g i=(Tr p _ (flux D g) i).val:=by
    change actHom (m:k) g (Tr p _ D.val (i-t g)-U (i-t g))-(Tr p _ D.val i-U i)=
      (layer (Geom (m:k)) e).subtype (Tr p _ (flux D g) i)
    rw [Tr_map,map_sub,show actHom (m:k) g (U (i-t g))=U i from hmove g i,
      sub_sub_sub_cancel_right]
    exact flux_eq p ht D g i
  refine ⟨⟨y,fun g i=>by rw [hf];exact (Tr p _ (flux D g) i).property⟩,hy,?_⟩
  exact fun g=>funext fun i=>Subtype.ext (hf g i)
end Board

namespace Dial
variable (M:Dial J V) [Fintype I] [Fintype B]

lemma atom_neg (v:V) (P:Vect u e) : M.atom (-v) P= -M.atom v P:=by
  apply AddMonoidHom.ext
  intro x
  rw [AddMonoidHom.neg_apply,atom_at,atom_at,mul_neg,map_neg,neg_smul]

omit [Fintype J] in
lemma atom_mod {x y:V} (P:Vect u e) (hd:(2:V)^e∣x-y) :
    M.atom x P=M.atom y P:=by
  apply AddMonoidHom.ext
  intro v
  let f:V→+Vect u e:=AddMonoidHom.mk' (fun z=>M.coeff (v*z) • P)
    (fun _ _=>by rw [mul_add,map_add,add_smul])
  exact residue f hd

def issue (a:I→V) (c:V) : Board u s e→+(G→Tangent V u e):=
  AddMonoidHom.mk' (M.source a c) (M.source_added a c)

lemma source_roll (D:Board u s e) (r:I) (hr:r+r=0) (ha:∀i,a (i+r)= -a i) (c:V) :
    M.source a c (Board.roll D r)= -M.source a c D:=by
  funext g
  rw [Pi.neg_apply,source,source,←Finset.sum_neg_distrib]
  conv_lhs=>rw [←Equiv.sum_comp (Equiv.addRight r)]
  refine Finset.sum_congr rfl fun i _=>?_
  rw [Equiv.coe_addRight,Board.flux_roll,add_assoc i r r,hr,add_zero,ha,mul_neg,atom_neg]

lemma source_cut (D:Board u s e) (r:I) (hr:r+r=0) (ha:∀i,a (i+r)= -a i) (c:V) :
    M.source a c (Board.cut D r)=(2:ℕ) • M.source a c D:=by
  change M.issue a c (D-Board.roll D r)=_
  rw [map_sub]
  change M.source a c D-M.source a c (Board.roll D r)=_
  rw [M.source_roll D r hr ha,sub_neg_eq_add,two_smul]

theorem source_pile (p:I→+B) (hc:∀i,(2:V)^e∣a i-b (p i))
    (D:Board u s e) (Y:Board u t e) (hy:∀g,flux Y g=Tr p _ (flux D g)) (c:V) :
    M.source b c Y=M.source a c D:=by
  funext g
  let f (i:B):Vect u e→+Tangent V u e:=AddMonoidHom.mk' (M.atom (c*b i)) (M.atom_linear _)
  rw [source,source,hy]
  change (∑i,f i (Integral.pile p (flux D g) i))=_
  simp only [Integral.pile,map_sum,apply_ite (f _),map_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _=>?_
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  exact (M.atom_mod (flux D g i) (show (2:V)^e∣c*a i-c*b (p i) from by
    rw [←mul_sub];exact dvd_mul_of_dvd_right (hc i) c)).symm

end Dial
end ReciprocalSums.EllipticCurves.Tower.Binary.Duo
end
