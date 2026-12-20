import ReciprocalSums.LocalConditions.Chordal
import ReciprocalSums.PrincipalSeries.Fall
import ReciprocalSums.PrincipalSeries.Rise

/-! Real clock dimensions, with no reduction modulo the residue characteristic.
The rank cost is computed on the same full thick R_k and its two-coordinate dual. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.DescentCohomology.Weave
open Module ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement
open scoped Classical
local notation "O" => ℤ_[2]

variable {n k r s : ℕ} {p : ArithmeticFiber n} (L : Lens p)

def tick (k : ℕ) : L.space k := AdjoinRoot.mk (L.raised k) L.test

theorem tick_nil (k : ℕ) : tick L k ^ k = 0 := by
  unfold tick
  rw [← map_pow]
  exact AdjoinRoot.mk_eq_zero.mpr (dvd_refl (L.raised k))

theorem rank_space (k : ℕ) : finrank O (L.space k) = k * (2^n * L.test.natDegree) := by
  obtain ⟨b⟩ := L.register k
  rw [finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ac_rfl

def lower (hr : r ≤ k) : L.space k →ₗ[O] L.space r where
  toFun := L.fall hr
  map_add' := map_add _
  map_smul' c a := by
    change L.fall hr (c • a) = c • L.fall hr a
    obtain ⟨b⟩ := L.register r
    apply b.repr.injective
    apply Finsupp.ext
    intro j
    let l : L.space k →+ O := (b.coord j).toAddMonoidHom.comp (L.fall hr).toAddMonoidHom
    change l (c • a) = b.coord j (c • L.fall hr a)
    rw [ReciprocalSums.DescentCohomology.Shore.dyadic_linear, map_smul]
    rfl

theorem lower_ker (hr : r ≤ k) : LinearMap.ker (lower L hr) =
    LinearMap.range (Algebra.lmul O (L.space k) (tick L k ^ r)) := by
  apply Submodule.ext
  intro a
  rw [LinearMap.mem_ker]
  change L.fall hr a = 0 ↔ ∃ b, tick L k ^ r * b = a
  rw [L.fall_ker hr]
  exact ⟨fun ⟨b,h⟩ => ⟨b,h.symm⟩, fun ⟨b,h⟩ => ⟨b,h.symm⟩⟩

theorem rank_tick (hi : r ≤ k) :
    finrank O (LinearMap.range ((Algebra.lmul O (L.space k) (tick L k)) ^ (k-r))) =
    r * (2^n * L.test.natDegree) := by
  obtain ⟨b⟩ := L.register k
  obtain ⟨c⟩ := L.register (k-r)
  let := Module.Finite.of_basis b
  let := Module.Finite.of_basis c
  have hj : k-r ≤ k := Nat.sub_le _ _
  have hs : Function.Surjective (lower L hj) := L.fall_surj hj
  have he := count_range (lower L hj)
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, rank_space, lower_ker, rank_space] at he
  rw [← map_pow]
  rw [Nat.sub_mul] at he
  have hrd := Nat.mul_le_mul_right (2^n * L.test.natDegree) hi
  omega

theorem row_dim (k : ℕ) :
    finrank O (LocalRow (L.space k)) = 2 * (k * (2^n * L.test.natDegree)) := by
  obtain ⟨b⟩ := L.register k
  let := Module.Finite.of_basis b
  let := Module.Free.of_basis b
  unfold LocalRow
  rw [Module.finrank_linearMap, Module.finrank_pi, Fintype.card_fin, rank_space, mul_comm]

theorem rank_rows (hr : r ≤ k) :
    2 * ((k-r)*(2^n*L.test.natDegree)) ≤
    finrank O (LinearMap.range (clockRow (tick L k) ^ r)) := by
  obtain ⟨b⟩ := L.register k
  obtain ⟨c⟩ := L.register r
  let := Module.Finite.of_basis b
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis c
  let := Module.Free.of_basis c
  let g := lower L hr
  have hg : Function.Surjective g := L.fall_surj hr
  let P := LinearMap.lcomp O (Fin 2 → O) g
  have hker : LinearMap.ker (clockRow (tick L k) ^ r) ≤ LinearMap.range P := by
    intro x hx
    rw [LinearMap.mem_ker, clockRow_pow] at hx
    have hk : LinearMap.ker g ≤ LinearMap.ker x := by
      rw [show LinearMap.ker g = _ from lower_ker L hr]
      rintro _ ⟨v,rfl⟩
      exact DFunLike.congr_fun hx v
    refine ⟨(g.liftOfSurjective hg) ⟨x,hk⟩, ?_⟩
    apply LinearMap.ext
    intro a
    exact LinearMap.equivOfSurjective_apply hg hk
  have hu := (Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le P)
  have hT := count_range (clockRow (tick L k) ^ r)
  change _ ≤ finrank O (LocalRow (L.space r)) at hu
  rw [row_dim] at hu hT
  rw [Nat.sub_mul]
  have hd := Nat.mul_le_mul_right (2^n*L.test.natDegree) hr
  omega

def orbit {R : Type} [CommRing R] [Algebra O R] (y : LocalRow R) :
    R →ₗ[O] LocalRow R where
  toFun a := clockRow a y
  map_add' a b := by
    apply LinearMap.ext
    intro z
    rw [clockRow_apply, add_mul, map_add]
    rfl
  map_smul' c a := by
    apply LinearMap.ext
    intro z
    rw [clockRow_apply, smul_mul_assoc, map_smul]
    rfl


theorem actual_bound {J : Type} [Fintype J] (M : Dial J (L.space k))
    (hr : r ≤ k) (hs : s ≤ k) (hD : 0 < L.test.natDegree)
    (U : Submodule O (LocalRow (L.space k)))
    (hkill : ∀ x ∈ U, ∀ v, x (tick L k ^ r * v) = 0)
    (w : LocalRow (L.space k))
    (hcup : ∀ x ∈ U, ∀ a : L.space k,
      ∑ j, detTwo (x (M.b j)) (w (a*M.c j)) = 0)
    (hread : r * (2^n*L.test.natDegree) ≤
      finrank O (LinearMap.range (orbit (clockRow (tick L k ^ (k-s)) w)))) :
    r ≤ s ∧ finrank O U ≤ s * (2^n * L.test.natDegree) := by
  let := Module.Finite.of_basis M.b
  let := Module.Free.of_basis M.b
  have hd : 0 < 2^n*L.test.natDegree := Nat.mul_pos (by positivity) hD
  refine mixed_rank hr hs hd (Algebra.lmul O (L.space k) (tick L k))
    (clockRow (tick L k)) (row_dim L k) (fun _ h => rank_tick L h) (rank_rows L hr)
    ?_ (crossForm M) (cross_injective M) ?_ U ?_ (orbit w) ?_ hcup ?_
  · rw [clockRow_pow, tick_nil]
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro v
    rw [clockRow_apply, zero_mul, map_zero]
    rfl
  · rw [clockRow_pow]
    exact cross_balance M _
  · intro x hx
    rw [clockRow_pow]
    exact LinearMap.ext (hkill x hx)
  · intro a
    rw [clockRow_pow, ← map_pow]
    apply LinearMap.ext
    intro v
    change w (a * (tick L k ^ (k-r) * v)) = w ((tick L k ^ (k-r) * a) * v)
    rw [mul_left_comm, mul_assoc]
  · rw [← map_pow]
    have he : (orbit w).comp (Algebra.lmul O (L.space k) (tick L k ^ (k-s))) =
        orbit (clockRow (tick L k ^ (k-s)) w) := by
      apply LinearMap.ext
      intro a
      apply LinearMap.ext
      intro v
      change w ((tick L k ^ (k-s) * a)*v) = w (tick L k ^ (k-s)*(a*v))
      rw [mul_assoc]
    rw [he]
    exact hread

end ReciprocalSums.DescentCohomology.Weave

end


/-! Return from the actual thin layer. The old finite image and the new transverse
orbit are still measured at *the same* high K. A choice of representatives is
used only to evaluate functions constant on each fibre. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace ReciprocalSums.DescentCohomology.Weave
open Module ReciprocalSums.EllipticCurves.Tower.Binary.Duo ReciprocalSums.EllipticCurves.Horizontal ReciprocalSums.DescentCohomology.Pass ReciprocalSums.DescentCohomology.Movement
open ReciprocalSums.DescentCohomology.Shore ReciprocalSums.EllipticCurves.Evaluation ReciprocalSums.Selmer ReciprocalSums.TateModule ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Tower
open scoped Classical
local notation "O" => ℤ_[2]
variable {n k r s : ℕ} {p : ArithmeticFiber n} (L : Lens p)

def reprLow (hs : s ≤ k) : L.space s → L.space k := Function.surjInv (L.fall_surj hs)

theorem fall_repr (hs : s ≤ k) (x : L.space s) :
    L.fall hs (reprLow L hs x) = x := Function.surjInv_eq (L.fall_surj hs) _

private theorem thin_value (hs : s ≤ k) (v : L.space k → V O)
    (ha : ∀ a b, v (a+b) = v a + v b) (hz : ∀ a, v (tick L k ^ s * a) = 0)
    (a : L.space k) : v (reprLow L hs (L.fall hs a)) = v a := by
  have he : L.fall hs (reprLow L hs (L.fall hs a) - a) = 0 := by
    rw [map_sub, fall_repr, sub_self]
  obtain ⟨z,hz'⟩ := (L.fall_ker hs _).mp he
  have h : reprLow L hs (L.fall hs a) = tick L k ^ s * z + a := sub_eq_iff_eq_add.mp hz'
  rw [h, ha, hz, zero_add]

def thin (hs : s ≤ k) (v : L.space k → V O) (ha : ∀ a b, v (a+b) = v a + v b)
    (hz : ∀ a, v (tick L k ^ s * a) = 0) : LocalRow (L.space s) := by
  let f (a : L.space s) := v (reprLow L hs a)
  have h (a : L.space k) : f (L.fall hs a) = v a := thin_value L hs v ha hz a
  have hadd (a b : L.space s) : f (a+b) = f a + f b := by
    obtain ⟨a,rfl⟩ := L.fall_surj hs a
    obtain ⟨b,rfl⟩ := L.fall_surj hs b
    rw [← map_add, h, h, h, ha]
  refine {toFun := f, map_add' := hadd, map_smul' := ?_}
  intro c a
  funext j
  let l : L.space s →+ O := AddMonoidHom.mk' (fun t => f t j)
    (fun x y => congrFun (hadd x y) j)
  exact dyadic_linear l c a

theorem thin_at (hs : s ≤ k) (v : L.space k → V O) (ha : ∀ a b, v (a+b) = v a + v b)
    (hz : ∀ a, v (tick L k ^ s * a) = 0) (a : L.space k) :
    thin L hs v ha hz (L.fall hs a) = v a := thin_value L hs v ha hz a

def thick (hs : s ≤ k) : LocalRow (L.space s) →ₗ[O] (L.space k → V O) where
  toFun v a := v (L.fall hs a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The whole transverse rank, not just a single nonzero reading, survives the
passage to R_s. -/
theorem transverse_rank (hs : s ≤ k) (v : L.space k → V O)
    (ha : ∀ a b, v (a+b) = v a + v b) (hz : ∀ a, v (tick L k ^ s * a) = 0)
    (W : L.space k →ₗ[O] (L.space k → V O)) (hW : ∀ a b, W a b = v (a*b)) :
    finrank O (LinearMap.range W) ≤ finrank O (LinearMap.range (orbit (thin L hs v ha hz))) := by
  obtain ⟨b⟩ := L.register s
  let := Module.Finite.of_basis b
  let := Module.Free.of_basis b
  have hm : LinearMap.range W ≤
      (LinearMap.range (orbit (thin L hs v ha hz))).map (thick L hs) := by
    rintro _ ⟨a,rfl⟩
    refine ⟨_, ⟨L.fall hs a,rfl⟩, ?_⟩
    funext z
    change thin L hs v ha hz (L.fall hs a * L.fall hs z) = W a z
    rw [←map_mul, thin_at, hW]
  exact (Submodule.finrank_mono hm).trans (Submodule.finrank_map_le _ _)

theorem recover_low {J : Type} [Fintype J] (M : Dial J (L.space s))
    (hr : r ≤ s) (hs : s ≤ k) (hD : 0 < L.test.natDegree)
    (U : Submodule O (L.space k → V O))
    (hU : ∀ x ∈ U, ∀ a b, x (a+b) = x a + x b)
    (hk : ∀ x ∈ U, ∀ v, x (tick L k ^ r * v) = 0)
    (w : L.space k → V O) (hw : ∀ a b, w (a+b) = w a + w b)
    (hz : ∀ a, w (tick L k ^ s * a) = 0)
    (W : L.space k →ₗ[O] (L.space k → V O)) (hW : ∀ a b, W a b = w (a*b))
    (hread : r * (2^n*L.test.natDegree) ≤ finrank O (LinearMap.range W))
    (hcup : ∀ x ∈ U, ∀ a : L.space s, ∑ j,
      detTwo (x (reprLow L hs (M.b j))) (w (reprLow L hs (a*M.c j))) = 0) :
    finrank O U ≤ s * (2^n*L.test.natDegree) := by
  let := Module.Finite.of_basis M.b
  let := Module.Free.of_basis M.b
  let Z := U.comap (thick L hs)
  have hcover : U ≤ Z.map (thick L hs) := by
    intro x hx
    have hkill (a : L.space k) : x (tick L k ^ s * a) = 0 := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hr
      rw [hd, pow_add, mul_assoc, hk x hx]
    let z := thin L hs x (hU x hx) hkill
    have he : thick L hs z = x := funext (thin_at L hs x (hU x hx) hkill)
    exact ⟨z, show thick L hs z ∈ U from he.symm ▸ hx, he⟩
  have hh := (Submodule.finrank_mono hcover).trans (Submodule.finrank_map_le _ _)
  refine hh.trans (actual_bound L M hr le_rfl hD Z ?_ (thin L hs w hw hz) ?_ ?_).2
  · intro x hx v
    obtain ⟨a,rfl⟩ := L.fall_surj hs v
    have h := hk _ (show thick L hs x ∈ U from hx) a
    change x (L.fall hs (tick L k ^ r * a)) = 0 at h
    rw [map_mul, map_pow, show L.fall hs (tick L k) = tick L s from rfl] at h
    exact h
  · intro x hx a
    have h := hcup _ (show thick L hs x ∈ U from hx) a
    have eq (u : L.space s) : thick L hs x (reprLow L hs u) = x u :=
      congrArg x (fall_repr L hs u)
    simp only [eq] at h
    exact h
  · have e : clockRow (tick L s ^ (s-s)) (thin L hs w hw hz) = thin L hs w hw hz := by
      apply LinearMap.ext
      intro x
      rw [clockRow_apply, Nat.sub_self, pow_zero, one_mul]
    rw [e]
    exact hread.trans (transverse_rank L hs w hw hz W hW)

theorem probe_bound {I J : Type} [Fintype J] {χ : Quad ℚ} (M : Dial J (L.space s))
    (hr : r ≤ s) (hs : s ≤ k) (hD : 0 < L.test.natDegree)
    (Y : Submodule O (World χ I (L.space k) → V O)) (g : I → cutGroup χ)
    (he : ∀ f ∈ Y, ∀ x a b, f (x,a+b) = f (x,a) + f (x,b))
    (hk : ∀ f ∈ Y, ∀ x a, f (x,tick L k ^ r * a) = 0)
    (w : L.space k → V O) (hw : ∀ a b, w (a+b) = w a + w b)
    (hz : ∀ a, w (tick L k ^ s * a) = 0)
    (W : L.space k →ₗ[O] (L.space k → V O)) (hW : ∀ a b, W a b = w (a*b))
    (hread : r * (2^n*L.test.natDegree) ≤ finrank O (LinearMap.range W))
    (hcup : ∀ f ∈ Y, ∀ a : L.space s, ∑ j,
      detTwo (f (g,reprLow L hs (M.b j))) (w (reprLow L hs (a*M.c j))) = 0) :
    finrank O (Y.map (readAt g)) ≤ s * (2^n*L.test.natDegree) := by
  refine recover_low L M hr hs hD _ ?_ ?_ w hw hz W hW hread ?_
  · rintro _ ⟨f,hf,rfl⟩
    exact he f hf g
  · rintro _ ⟨f,hf,rfl⟩
    exact hk f hf g
  · rintro _ ⟨f,hf,rfl⟩
    exact hcup f hf

end ReciprocalSums.DescentCohomology.Weave

end
