import ReciprocalSums.DescentCohomology.CTBoth

/-!
# Exact order of both new tame factors on the anti-cyclotomic edge

The trace is even on the genuine E(m) Tate module (by the J isogeny).
A shift of four mod eight has first term t^4 after subtracting one.
Each new place therefore contributes eight powers of t, with leading
bit one.  No division by two is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace ReciprocalSums.DescentCohomology.Tip
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open ReciprocalSums.TameSymbols PowerSeries ReciprocalSums.DescentCohomology.Glue ReciprocalSums.DescentCohomology.Turn
open scoped Classical

def Start (i : ℕ) (w : PS) : Prop :=
  ∃ u : PS, w=X^i*u ∧ constantCoeff u=1

variable {i j : ℕ} {w w' : PS}

theorem Start.mul (h : Start i w) (k : Start j w') : Start (i+j) (w*w') := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := k
  exact ⟨u*v,by rw [pow_add]; ring,by rw [map_mul,hu,hv,mul_one]⟩

theorem Start.top (h : Start i w) : coeff i w=1 := by
  obtain ⟨u,rfl,hu⟩ := h
  simpa only [zero_add,coeff_zero_eq_constantCoeff,hu] using coeff_X_pow_mul u i 0

theorem transition {a : ℕ} (ha : a%8=4) :
    Start 4 (ReciprocalSums.TameSymbols.twist a+1) := by
  have hh (i : ℕ) (hi : i≤4) :
      coeff i (ReciprocalSums.TameSymbols.twist a+1)=coeff i ((X:PS)^4) := by
    have hs := twist_low (k:=3) (i:=i) (by omega) a
    have hp : ReciprocalSums.TameSymbols.twist 4=1+X^4 := twist_power 2
    rw [show a%2^3=4 from ha,hp] at hs
    rw [map_add,hs,←map_add,add_right_comm,Cycle.twice,zero_add]
  have hd : (X:PS)^4 ∣ ReciprocalSums.TameSymbols.twist a+1 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [hh i hi.le,coeff_X_pow,ite_eq_right hi.ne]
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,hu,?_⟩
  have ht := hh 4 le_rfl
  rw [coeff_X_pow_self,hu] at ht
  have he : coeff 4 (X^4*u)=constantCoeff u := by
    simpa only [zero_add,coeff_zero_eq_constantCoeff] using coeff_X_pow_mul u 4 0
  exact he.symm.trans ht

variable {a p n k : ℕ} {m ε : ℚ} {v : ReciprocalSums.OnePlace.Dyadic}

theorem trace_bit (z : Sample k ε m) (g : GI) :
    PadicInt.toZMod (J_matrix z g).trace=0 := by
  have he := J_trace_two z g
  change PadicInt.toZModPow 1 _=0 at he
  rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,pow_one] at he
  rwa [←RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p]

theorem det_bit (z : Sample k ε m) (g : GI) :
    PadicInt.toZMod (J_matrix z g).det=1 := by
  have hz : PadicInt.toZMod (J_matrix z g).det ≠ 0 := by
    refine left_ne_zero_of_mul_eq_one (show PadicInt.toZMod (J_matrix z g).det *
      PadicInt.toZMod (J_matrix z g⁻¹).det=1 from ?_)
    rw [←map_mul,←Matrix.det_mul,←map_mul,mul_inv_cancel,map_one,Matrix.det_one,map_one]
  exact (show ∀ y : ZMod 2, y≠0 → y=1 by decide) _ hz

theorem factor (z : Sample k ε m) (A : Axes (Geom m)) (g : GI)
    (hp : ¬p∣2) (hp' : p.Prime) (ha : a%8=4) :
    Start 8 (under (turn (matrix A (ReciprocalSums.Shear.rho m) g) a p)) := by
  have hr : PadicInt.toZMod (p:ℤ_[2])=1 := by
    have ho : p≠2 := fun h => hp (h ▸ dvd_refl _)
    have hi := hp'.eq_two_or_odd.resolve_left ho
    rw [map_natCast]
    apply ZMod.val_injective
    rw [ZMod.val_natCast,ZMod.val_one]
    exact hi
  obtain ⟨h₀,h₁⟩ := isogeny_invariants z A g
  have h' : under (turn (matrix A (ReciprocalSums.Shear.rho m) g) a p)=
      (ReciprocalSums.TameSymbols.twist a+1)*(ReciprocalSums.TameSymbols.twist a+1) := by
    rw [formula,h₀,h₁]
    simp only [under,map_add,map_sub,map_mul,map_pow,map_one,map_C,map_X,
      trace_bit,det_bit,hr,map_zero,zero_mul,sub_zero,one_mul,one_pow]
    unfold ReciprocalSums.TameSymbols.twist
    have ht : (2:PS)=0 := by rw [←one_add_one_eq_two,Cycle.twice]
    rw [←sq,add_sq,ht,zero_mul,zero_mul,add_zero,one_pow]
  rw [h']
  exact (transition ha).mul (transition ha)

theorem sign (h : shave 3 v=Multiplicative.ofAdd 4) :
    shave 3 v⁻¹=Multiplicative.ofAdd 4 := by
  rw [map_inv,h];decide

theorem fourth (h : shave 3 v=Multiplicative.ofAdd 4) :
    shave 2 v=1 := by
  have hh : ReciprocalSums.TateModule.digits 3 v.toAdd=4 := congrArg Multiplicative.toAdd h
  change ReciprocalSums.TateModule.digits 2 v.toAdd=0
  rw [ReciprocalSums.TateModule.digits,←PadicInt.cast_toZModPow (p:=2) 2 3 (by decide)]
  change ZMod.cast (ReciprocalSums.TateModule.digits 3 v.toAdd)=(_ : ZMod (2^2))
  rw [hh];decide

theorem marked (hn : 3≤n) (h : shave 3 v=Multiplicative.ofAdd 4) :
    exponent n v%8=4 := by
  have hh : ReciprocalSums.TateModule.digits 3 v.toAdd=4 := congrArg Multiplicative.toAdd h
  have he : (exponent n v : ZMod (2^3))=4 := by
    rw [←hh]
    exact (ZMod.cast_eq_val (ReciprocalSums.TateModule.digits n v.toAdd)).symm.trans
      (PadicInt.cast_toZModPow 3 n hn v.toAdd)
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast] at hv
  exact hv

open ReciprocalSums.DescentCohomology.Spread ReciprocalSums.DescentCohomology.Nine

theorem marked_pair (z : Sample k ε m) (A : Axes (Geom m))
    (g g' : GI) (hp : ¬p∣2) (hp' : p.Prime) (hn : 3≤n)
    (h : shave 3 v=Multiplicative.ofAdd 4) :
    Start 16 (under (turn (matrix A (ReciprocalSums.Shear.rho m) g) (exponent n v) p) *
      under (turn (matrix A (ReciprocalSums.Shear.rho m) g') (exponent n v⁻¹) p)) :=
  (factor z A g hp hp' (marked hn h)).mul (factor z A g' hp hp' (marked hn (sign h)))

theorem capstone {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {M : Type} [AddCommGroup M]
    (D : Wing.Datum M) (a : I → Dual.Char M) (b : J ⊕ J → Dual.Char M)
    (B : Bool → Matrix J J Sheet) (h : Stack D a b B)
    (ho : Start 16 (under (edge (B false).det)*under (edge (B true).det))) :
    let l := Sum.elim a b
    let r := Fintype.card (I ⊕ (J ⊕ J))
    Wing.Sees D l ∧
    ∃ R : Matrix (I ⊕ (J ⊕ J)) (I ⊕ (J ⊕ J)) Sheet,
      (∀ i y, Wing.row D l (R i) y=0) ∧
      Start (Fintype.card I+16) (under (edge R.det)) ∧
      coeff (r+4*r) (Nine.residual R.det)=1 := by
  obtain ⟨hs,e,he,G,R,hr,hE,hC⟩ := h
  refine ⟨hs,R,hr,?_,hC⟩
  rw [hE,block_edge,map_mul,map_mul,old_digit e he]
  exact Start.mul (show Start (Fintype.card I) (X^Fintype.card I)
    from ⟨1,(mul_one _).symm,map_one _⟩) ho

end ReciprocalSums.DescentCohomology.Tip
end
