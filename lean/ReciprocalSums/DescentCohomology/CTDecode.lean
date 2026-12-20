import ReciprocalSums.DescentCohomology.CTRamLog
import ReciprocalSums.DescentCohomology.CTPhase
import ReciprocalSums.DescentCohomology.CTFrequency

/-!
# Fold the same logarithm coefficients by the inertia address

The Frobenius translation need not be purely in the tame direction.
There is no quotient by the size of the tame group and no independent
choice of coefficients for different characters.  Multiplying the ramified
shell by 2^n gives an integral table simultaneously for all addresses.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.Selmer CM.AxisPair ReciprocalSums.Frobenius Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {m:ℚ} {n h:ℕ} {Z:Points (m:C)→+C}
    {ζ:A} {u:ZMod (2^n)→CM.Tate.U n} {g:ZMod (2^n)→G}
    {B:Type} [AddCommGroup B] [Fintype B] {V:B→Geom (m:k)}
    {d:B} {f:G} {x:L}

def folded (q:ZMod (2^n)→+B) (c:ZMod (2^n)→B→O) (j:B) : O :=
  ∑t,c t (j+q t)

theorem anticlock (q:ZMod (2^n)→+B) (Y:B→C)
    (η:AddChar B C) (ξ:AddChar (ZMod (2^n)) C)
    (he:∀t,ξ t=η (-q t)) (t:ZMod (2^n)) :
    (∑j,η j * (ξ (-t)*Y (j+q t))) = weighted η id Y := by
  rw [weighted,←Equiv.sum_comp (Equiv.addRight (q t)) (fun j=>η (id j)*Y j)]
  refine sum_congr rfl fun j _=>?_
  simp only [id,Equiv.coe_addRight,he,map_neg,neg_neg,AddChar.map_add_eq_mul,mul_assoc]

theorem literal_weight (q:ZMod (2^n)→+B)
    (hs:∀t,∀i,act (m:k) (g t) (V i)=V (i+q t))
    (η:AddChar B C) (ξ:AddChar (ZMod (2^n)) C)
    (he:∀t,ξ t=η (-q t)) :
    weighted η id (fun i=>literal m g Z (V i) ξ) =
      (2:C)^n*weighted η id (Z ∘ local_view m ∘ V) := by
  unfold weighted literal
  simp only [mul_sum,hs,id]
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl (fun t _=>anticlock q (Z ∘ local_view m ∘ V) η ξ he t)) ?_
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,weighted,id,mul_sum]

theorem fold_weight (q:ZMod (2^n)→+B) (c:ZMod (2^n)→B→O)
    (η:AddChar B C) (ξ:AddChar (ZMod (2^n)) C)
    (he:∀t,ξ t=η (-q t)) :
    (∑t,ξ t*weighted η id (pulse (fun i=>(c t i:k)))) =
      weighted η id (pulse (fun i=>(folded q c i:k))) := by
  have cast (i:B) : (folded q c i:k)=∑t,(c t (i+q t):k) :=
    map_sum (algebraMap O k) (fun t=>c t (i+q t)) univ
  unfold weighted pulse
  simp only [cast,map_sum,mul_sum,id]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _=>?_
  conv_lhs => rw [←Equiv.sum_comp (Equiv.addRight (q t))]
  refine sum_congr rfl fun i _=>?_
  rw [Equiv.coe_addRight,he,←mul_assoc,←AddChar.map_add_eq_mul,
    show -q t+(i+q t)=i by abel]

theorem paired_weight (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    {c:ZMod (2^n)→B→k} (H:bareLog m f x h d ζ g Z V c)
    (η:AddChar B C) (ξ:AddChar (ZMod (2^n)) C) :
    weighted η id (fun i=>literal m g Z (V i) ξ) =
      CM.Tate.kernel ξ (High.branch hζ) 1 * (phase f x (2^h) (η d) *
        ∑t,ξ t * weighted η id (pulse (c t))) := by
  conv_lhs =>
    unfold weighted
    simp only [H hζ,High.weighted,id,mul_sum]
    rw [sum_comm]
  conv_rhs => simp only [mul_sum]
  refine sum_congr rfl fun t _=>?_
  rw [mul_left_comm (phase f x (2^h) (η d)) (ξ t)]
  rw [←weave_weight]
  unfold weighted
  simp only [mul_sum,id,Function.comp_apply]
  refine sum_congr rfl fun i _=>?_
  ring

theorem moved_sheet (s:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    (hZ:NormalLog (m:=m) Z) (H:HalfLine m ζ V) (hf:cyclo 2 f) (hfix:f ζ=ζ)
    (hd:(2:ℕ)^h•d=0) (hs:∀i,act (m:k) f (V i)=V (i+d)) (hx:Normal f (2^h) x)
    (q:ZMod (2^n)→+B) (ht:∀t,∀i,act (m:k) (g t) (V i)=V (i+q t)) :
    ∃p:B→O,∀(η:AddChar B C) (ξ:AddChar (ZMod (2^n)) C), (∀t,ξ t=η (-q t)) →
      ‖phase f x (2^h) (η d)‖=1 ∧
      (2:C)^n*weighted η id (Z ∘ local_view m ∘ V) =
        CM.Tate.kernel ξ (High.branch hζ) 1 * (phase f x (2^h) (η d) *
          weighted η id (pulse (fun i=>(p i:k)))) := by
  obtain ⟨c,hc⟩:=ramified_weave s hζ hZ H hf hfix hd hs hx
  refine ⟨folded q c,?_⟩
  intro η ξ he
  refine ⟨phase_unit h hx ?_ (char_finite η d).2,?_⟩
  · rw [←AddChar.map_nsmul_eq_pow,hd,AddChar.map_zero_eq_one]
  rw [←literal_weight q ht η ξ he,paired_weight hζ hc η ξ,fold_weight q c η ξ he]

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end

/-!
# Recover the ramified coordinates with a fixed denominator

The only loss here is 2^n, independent of the tame height h.
The proof uses character orthogonality on the *fixed ramified* group
only, and never divides by the cardinality of the moving tame group.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.Selmer CM.AxisPair ReciprocalSums.Frobenius Finset
open scoped Classical
local notation "C" => ℂ_[2]
local notation "A" => PadicAlgCl 2
local notation "G" => Γ ℚ_[2]
local notation "k" => ℚ_[2]
local notation "O" => ℤ_[2]
variable {m:ℚ} {n h:ℕ} {Z:Points (m:C)→+C}
    {ζ:A} {u:ZMod (2^n)→CM.Tate.U n} {g:ZMod (2^n)→G}
    {B:Type} [AddCommGroup B] [Fintype B] {V:B→Geom (m:k)}
    {d:B} {f:G} {x:L}


open ReciprocalSums.DescentCohomology.Ink (heard hear)

def recoil (t:ZMod (2^n)) : Equiv.Perm (ZMod (2^n)) where
  toFun s:=t-s
  invFun s:=t-s
  left_inv s:=sub_sub_cancel t s
  right_inv s:=sub_sub_cancel t s

def betaRow (g:ZMod (2^n)→G) (ζ:A) (j:ZMod (2^n)) : C :=
  evaluate2 (g j (ζ+ζ⁻¹))

omit [Fintype B] in
theorem recover_row (s:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    {c:ZMod (2^n)→B→k} (H:bareLog m f x h d ζ g Z V c)
    (q:ZMod (2^n)→+B) (ht:∀t,∀i,act (m:k) (g t) (V i)=V (i+q t))
    (i:B) (v:ZMod (2^n)) :
    (∑j,betaRow g ζ (j-v)*toC (weave f x (2^h) d (c j) i)) =
      Z (local_view m (V (i-q v))) := by
  let a (t:ZMod (2^n)) := Z (local_view m (V (i-q t)))
  let b (t:ZMod (2^n)) := ∑j,betaRow g ζ (j-t)*toC (weave f x (2^h) d (c j) i)
  have eq : a=b := by
    apply heard (φ:=RingHom.id C) (fun _ _ h=>h)
    intro θ
    have ha:hear (RingHom.id C) θ a=literal m g Z (V i) θ := by
      unfold hear literal
      conv_lhs => rw [←Equiv.sum_comp (recoil 0)]
      refine sum_congr rfl fun t _=>?_
      change θ (0-t) * a (0-t) = _
      simp only [a,zero_sub,map_neg,sub_neg_eq_add,ht]
    rw [ha,H hζ,←s.value hζ]
    unfold High.reading High.weighted hear b
    simp only [RingHom.id_apply,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun t _=>?_
    rw [sum_mul]
    conv_rhs => rw [←Equiv.sum_comp (recoil t)]
    refine sum_congr rfl fun j _=>?_
    change (θ (-j)*betaRow g ζ j)*(toC (weave f x (2^h) d (c t) i)*θ t)=
      θ (t-j)*(betaRow g ζ (t-(t-j))*toC (weave f x (2^h) d (c t) i))
    rw [sub_sub_cancel,sub_eq_add_neg,AddChar.map_add_eq_mul]
    ring
  exact (congrFun eq v).symm

omit [Fintype B] in
theorem fold_weave (q:ZMod (2^n)→+B) (c:ZMod (2^n)→B→O) (i:B) :
    toC (weave f x (2^h) d (fun y=>(folded q c y:k)) i)=
      ∑j,toC (weave f x (2^h) d (fun y=>(c j y:k)) (i+q j)) := by
  have cast (a:B) : (folded q c a:k)=∑t,(c t (a+q t):k) :=
    map_sum (algebraMap O k) (fun t=>c t (a+q t)) univ
  unfold weave cluster
  simp only [cast,map_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _=>sum_congr rfl fun t _=>?_
  rw [show i-t•d+q j=i+q j-t•d by abel]

def rebuilt (g:ZMod (2^n)→G) (ζ:A) (q:ZMod (2^n)→+B)
    (f:G) (x:L) (h:ℕ) (d:B) (p:B→O) (i:B) : C :=
  ∑s,betaRow g ζ s * toC (weave f x (2^h) d (fun y=>(p y:k)) (i-q s))

omit [Fintype B] in
theorem fixed_cost (s:High.Mark ζ u g) (hζ:IsPrimitiveRoot ζ (2^(n+2):ℕ))
    {c:ZMod (2^n)→B→O} (H:bareLog m f x h d ζ g Z V (fun t i=>(c t i:k)))
    (q:ZMod (2^n)→+B) (ht:∀t,∀i,act (m:k) (g t) (V i)=V (i+q t))
    (i:B) :
    rebuilt g ζ q f x h d (folded q c) i=(2:C)^n*Z (local_view m (V i)) := by
  unfold rebuilt
  simp only [fold_weave,mul_sum]
  rw [sum_comm]
  calc
    _=∑t,∑v,betaRow g ζ (t-v)*toC (weave f x (2^h) d (fun y=>(c t y:k)) (i+q v)):=by
      refine sum_congr rfl fun t _=>?_
      conv_lhs => rw [←Equiv.sum_comp (recoil t)]
      refine sum_congr rfl fun v _=>?_
      change betaRow g ζ (t-v)*toC (weave f x (2^h) d (fun y=>(c t y:k)) (i-q (t-v)+q t))=_
      rw [map_sub,show i-(q t-q v)+q t=i+q v by abel]
    _=∑_v:ZMod (2^n),Z (local_view m (V i)):=by
      rw [sum_comm]
      refine sum_congr rfl fun v _=>?_
      simpa only [add_sub_cancel_right] using recover_row s hζ H q ht (i+q v) v
    _=_:=by rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
end
