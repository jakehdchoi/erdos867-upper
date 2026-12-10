module

public import Erdos867Upper.Cert0.Data

@[expose] public section

open Finset
namespace LTS.Cert867

theorem valid0_0 : block compatible0 0 32 := by decide +kernel
theorem valid0_1 : block compatible0 32 32 := by decide +kernel
theorem valid0_2 : block compatible0 64 32 := by decide +kernel
theorem valid0_3 : block compatible0 96 32 := by decide +kernel
theorem valid0_4 : block compatible0 128 32 := by decide +kernel
theorem valid0_5 : block compatible0 160 32 := by decide +kernel
theorem valid0_6 : block compatible0 192 32 := by decide +kernel
theorem valid0_7 : block compatible0 224 32 := by decide +kernel
theorem valid0_8 : block compatible0 256 32 := by decide +kernel
theorem valid0_9 : block compatible0 288 32 := by decide +kernel
theorem valid0_10 : block compatible0 320 32 := by decide +kernel
theorem valid0_11 : block compatible0 352 32 := by decide +kernel
theorem valid0_12 : block compatible0 384 32 := by decide +kernel
theorem valid0_13 : block compatible0 416 32 := by decide +kernel
theorem valid0_14 : block compatible0 448 32 := by decide +kernel
theorem valid0_15 : block compatible0 480 32 := by decide +kernel
theorem valid0_16 : block compatible0 512 32 := by decide +kernel
theorem valid0_17 : block compatible0 544 32 := by decide +kernel
theorem valid0_18 : block compatible0 576 32 := by decide +kernel
theorem valid0_19 : block compatible0 608 32 := by decide +kernel
theorem valid0_20 : block compatible0 640 32 := by decide +kernel
theorem valid0_21 : block compatible0 672 32 := by decide +kernel
theorem valid0_22 : block compatible0 704 32 := by decide +kernel
theorem valid0_23 : block compatible0 736 32 := by decide +kernel
theorem valid0_24 : block compatible0 768 32 := by decide +kernel
theorem valid0_25 : block compatible0 800 32 := by decide +kernel
theorem valid0_26 : block compatible0 832 32 := by decide +kernel
theorem valid0_27 : block compatible0 864 32 := by decide +kernel
theorem valid0_28 : block compatible0 896 32 := by decide +kernel
theorem valid0_29 : block compatible0 928 32 := by decide +kernel
theorem valid0_30 : block compatible0 960 32 := by decide +kernel
theorem valid0_31 : block compatible0 992 32 := by decide +kernel
theorem valid0_32 : block compatible0 1024 32 := by decide +kernel
theorem valid0_33 : block compatible0 1056 32 := by decide +kernel
theorem valid0_34 : block compatible0 1088 32 := by decide +kernel
theorem valid0_35 : block compatible0 1120 32 := by decide +kernel
theorem valid0_36 : block compatible0 1152 32 := by decide +kernel
theorem valid0_37 : block compatible0 1184 32 := by decide +kernel
theorem valid0_38 : block compatible0 1216 32 := by decide +kernel
theorem valid0_39 : block compatible0 1248 32 := by decide +kernel
theorem valid0_40 : block compatible0 1280 32 := by decide +kernel
theorem valid0_41 : block compatible0 1312 32 := by decide +kernel
theorem valid0_42 : block compatible0 1344 32 := by decide +kernel
theorem valid0_43 : block compatible0 1376 32 := by decide +kernel
theorem valid0_44 : block compatible0 1408 32 := by decide +kernel
theorem valid0_45 : block compatible0 1440 32 := by decide +kernel
theorem valid0_46 : block compatible0 1472 32 := by decide +kernel
theorem valid0_47 : block compatible0 1504 32 := by decide +kernel
theorem valid0_48 : block compatible0 1536 32 := by decide +kernel
theorem valid0_49 : block compatible0 1568 32 := by decide +kernel
theorem valid0_50 : block compatible0 1600 32 := by decide +kernel
theorem valid0_51 : block compatible0 1632 32 := by decide +kernel
theorem valid0_52 : block compatible0 1664 32 := by decide +kernel
theorem valid0_53 : block compatible0 1696 32 := by decide +kernel
theorem valid0_54 : block compatible0 1728 32 := by decide +kernel
theorem valid0_55 : block compatible0 1760 32 := by decide +kernel
theorem valid0_56 : block compatible0 1792 32 := by decide +kernel
theorem valid0_57 : block compatible0 1824 32 := by decide +kernel
theorem valid0_58 : block compatible0 1856 32 := by decide +kernel
theorem valid0_59 : block compatible0 1888 17 := by decide +kernel
set_option maxRecDepth 100000 in
theorem base_valid0 : block compatible0 0 1905 :=
  (@block_union _ 0 960 945 (@block_union _ 0 480 480 (@block_union _ 0 224 256 (@block_union _ 0 96 128 (@block_union _ 0 32 64 valid0_0 (@block_union _ 32 32 32 valid0_1 valid0_2)) (@block_union _ 96 64 64 (@block_union _ 96 32 32 valid0_3 valid0_4) (@block_union _ 160 32 32 valid0_5 valid0_6))) (@block_union _ 224 128 128 (@block_union _ 224 64 64 (@block_union _ 224 32 32 valid0_7 valid0_8) (@block_union _ 288 32 32 valid0_9 valid0_10)) (@block_union _ 352 64 64 (@block_union _ 352 32 32 valid0_11 valid0_12) (@block_union _ 416 32 32 valid0_13 valid0_14)))) (@block_union _ 480 224 256 (@block_union _ 480 96 128 (@block_union _ 480 32 64 valid0_15 (@block_union _ 512 32 32 valid0_16 valid0_17)) (@block_union _ 576 64 64 (@block_union _ 576 32 32 valid0_18 valid0_19) (@block_union _ 640 32 32 valid0_20 valid0_21))) (@block_union _ 704 128 128 (@block_union _ 704 64 64 (@block_union _ 704 32 32 valid0_22 valid0_23) (@block_union _ 768 32 32 valid0_24 valid0_25)) (@block_union _ 832 64 64 (@block_union _ 832 32 32 valid0_26 valid0_27) (@block_union _ 896 32 32 valid0_28 valid0_29))))) (@block_union _ 960 480 465 (@block_union _ 960 224 256 (@block_union _ 960 96 128 (@block_union _ 960 32 64 valid0_30 (@block_union _ 992 32 32 valid0_31 valid0_32)) (@block_union _ 1056 64 64 (@block_union _ 1056 32 32 valid0_33 valid0_34) (@block_union _ 1120 32 32 valid0_35 valid0_36))) (@block_union _ 1184 128 128 (@block_union _ 1184 64 64 (@block_union _ 1184 32 32 valid0_37 valid0_38) (@block_union _ 1248 32 32 valid0_39 valid0_40)) (@block_union _ 1312 64 64 (@block_union _ 1312 32 32 valid0_41 valid0_42) (@block_union _ 1376 32 32 valid0_43 valid0_44)))) (@block_union _ 1440 224 241 (@block_union _ 1440 96 128 (@block_union _ 1440 32 64 valid0_45 (@block_union _ 1472 32 32 valid0_46 valid0_47)) (@block_union _ 1536 64 64 (@block_union _ 1536 32 32 valid0_48 valid0_49) (@block_union _ 1600 32 32 valid0_50 valid0_51))) (@block_union _ 1664 128 113 (@block_union _ 1664 64 64 (@block_union _ 1664 32 32 valid0_52 valid0_53) (@block_union _ 1728 32 32 valid0_54 valid0_55)) (@block_union _ 1792 64 49 (@block_union _ 1792 32 32 valid0_56 valid0_57) (@block_union _ 1856 32 17 valid0_58 valid0_59))))))

end LTS.Cert867
