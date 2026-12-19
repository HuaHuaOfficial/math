import ReciprocalSums.ModularForms.CrossHBand

/-! Generic descent from a shifted transversal to the test ring. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad.Radial
open ReciprocalSums.Selmer (Γ resGal)
open ReciprocalSums.CrossPrime.Triad.Artin
open ReciprocalSums.DescentCohomology.Dual
open Matrix
open scoped Classical Matrix
open ReciprocalSums.DescentCohomology.Movement ReciprocalSums.DescentCohomology.Pass
open ReciprocalSums.DescentCohomology.Radial (Reads Sender Depth transpose_action Shift Accord gap transpose_1)
variable {n b e:ℕ} {J:Type} [Fintype J] [DecidableEq J]
    {P:Type} [AddCommGroup P] {Y Z:Module.End ℤ P} {p:Polynomial (Store n)}
variable {l:J→ReciprocalSums.DescentCohomology.Dual.Char P} {w:J→ReciprocalSums.DescentCohomology.Dual.Char (Store n)} {W:Sender P n}

omit [DecidableEq J] [Fintype J] in
theorem blank (h:Reads (n:=n) (P:=P) Y l W (0:J→ReciprocalSums.DescentCohomology.Dual.Char (Store n)))
    (hi:Function.Injective (probes Y l (b+1))):W=0:=by
  apply h.unique _ hi
  exact ⟨fun z=>by simp,fun i z=>by simp⟩

def evaluate (Z:Module.End ℤ P) (W:Sender P n) (p:Polynomial (Store n)) : Sender P n where
  toFun z:=∑j∈Finset.range (p.natDegree+1), (Z^j) (W (p.coeff j*z))
  map_zero':=by simp
  map_add' x y:=by simp only [mul_add,map_add,Finset.sum_add_distrib]

theorem relation {B:Matrix J J (Store n)}
    (hv:∀j:ℕ,Reads (n:=n) (P:=P) Y l ((Z^j).toAddMonoidHom.comp W)
      (transpose_action (B^j) w)) (p:Polynomial (Store n)):
    Reads (n:=n) (P:=P) Y l (evaluate Z W p) (transpose_action (Polynomial.aeval B p) w):=by
  let A:=Finset.range (p.natDegree+1)
  have he (z:Store n):evaluate Z W p z=∑j∈A,(Z^j) (W (p.coeff j*z)):=rfl
  refine ⟨fun z=>?_,fun i z=>?_⟩
  · rw [he,map_sum,he]
    refine Finset.sum_congr rfl fun j _=>?_
    have hh:=(hv j).gap_action (p.coeff j*z)
    rw [mul_left_comm] at hh
    exact hh
  · rw [he,map_sum]
    change _=∑k,w k (Polynomial.aeval B p i k*z)
    rw [Polynomial.aeval_eq_sum_range]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,map_sum]
    rw [Finset.sum_comm (s:=Finset.univ)]
    refine Finset.sum_congr rfl fun j _=>?_
    have hh:= (hv j).first i (p.coeff j*z)
    change (l i) ((Z^j) (W (p.coeff j*z)))=∑k,w k ((B^j) i k*(p.coeff j*z)) at hh
    rw [hh]
    exact Finset.sum_congr rfl fun k _=>by
      apply congrArg (w k)
      ac_rfl

theorem vanishing {B:Matrix J J (Store n)}
    (hi:Function.Injective (probes Y l (b+1)))
    (hv:∀j:ℕ,Reads (n:=n) (P:=P) Y l ((Z^j).toAddMonoidHom.comp W)
      (transpose_action (B^j) w)) (p:Polynomial (Store n)) :
    evaluate Z W p=0 ↔ transpose_action (Polynomial.aeval B p) w=0:=by
  have h:=relation hv p
  constructor
  · intro he
    funext i
    apply AddMonoidHom.ext
    intro z
    have hh:=h.first i z
    rw [he,AddMonoidHom.zero_apply,map_zero] at hh
    exact hh.symm
  · intro he
    rw [he] at h
    exact blank h hi
theorem acquire {B:Matrix J J (Store n)}
    (hi:Function.Injective (probes Y l (b+1))) (hw:∀j,Depth e (w j))
    (hv:∀j:ℕ,Reads (n:=n) (P:=P) Y l ((Z^j).toAddMonoidHom.comp W)
      (transpose_action (B^j) w)) (hk:transpose_action (Polynomial.aeval B p) w=0):
    ∃G:Shift P p,Accord P Y Z e p G ∧ Descent Z W p G:=by
  have hh:∀z:Store n,decode Z W (p*Polynomial.C z)=0:=by
    intro z
    rw [decode_scaled]
    exact DFunLike.congr_fun ((vanishing hi hv p).mpr hk) z
  obtain ⟨G,hG⟩:=ReciprocalSums.DescentCohomology.Pass.descend hh
  have ht:Reads (n:=n) (P:=P) Y l W w:=by
    have h0:=hv 0
    rw [pow_zero,pow_zero,transpose_1] at h0
    exact h0
  refine ⟨G,⟨hG.left Y (gap n) ?_,fun z=>(hG.step z).symm,hG.torsion _ (ht.depth hi hw)⟩,hG⟩
  exact fun j x=>(hv j).gap_action x


end ReciprocalSums.CrossPrime.Triad.Radial

end
