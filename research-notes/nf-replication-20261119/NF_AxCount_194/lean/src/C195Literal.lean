module
public import C195Rows
public import NumericalEmitterChecking
@[expose] public section
/-! The input is the 3443-site register CFG decoded from the 196-state source file, split
at the exact entry and exit ordinals of the changed AX block. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace C195.Literal
open NF192.Numerical NF192.Emitter
def pre0 : List Instruction := [
  .dec 8 2 1, .jump 10, .inc 0 3, .dec 0 7 4, .inc 8 5, .inc 6 6,
  .jump 3, .dec 6 10 8, .inc 0 9, .jump 7, .dec 8 18 11, .inc 7 12,
  .dec 6 14 13, .jump 17, .dec 7 17 15, .inc 6 16, .jump 14, .jump 10,
  .dec 7 21 19, .inc 8 20, .jump 18, .dec 6 24 22, .inc 3 23, .jump 21,
  .dec 8 32 25, .inc 7 26, .dec 6 28 27, .jump 31, .dec 7 31 29, .inc 6 30,
  .jump 28, .jump 24, .dec 7 35 33, .inc 8 34, .jump 32, .dec 6 38 36,
  .inc 4 37, .jump 35, .dec 3 3396 39, .dec 3 3322 40]
def pre : List Instruction := [pre0].flatten
def mid0 : List Instruction := [
  .dec 8 48 41, .inc 7 42, .dec 6 44 43, .jump 47, .dec 7 47 45, .inc 6 46,
  .jump 44, .jump 40, .dec 7 51 49, .inc 8 50, .jump 48, .dec 6 54 52,
  .inc 5 53, .jump 51, .dec 1 57 55, .inc 6 56, .jump 54, .dec 2 60 58,
  .inc 1 59, .jump 57, .dec 1 64 61, .inc 7 62, .inc 6 63, .jump 60,
  .dec 6 70 65, .inc 7 66, .dec 6 69 67, .inc 1 68, .jump 66, .jump 60,
  .dec 7 73 71, .inc 2 72, .jump 70, .dec 3 77 74, .inc 6 75, .inc 1 76,
  .jump 73, .dec 6 80 78, .inc 3 79, .jump 77, .dec 1 83 81, .inc 6 82,
  .jump 80, .dec 2 86 84, .inc 1 85, .jump 83, .dec 1 90 87, .inc 7 88]
def mid1 : List Instruction := [
  .inc 6 89, .jump 86, .dec 6 96 91, .inc 7 92, .dec 6 95 93, .inc 1 94,
  .jump 92, .jump 86, .dec 7 99 97, .inc 2 98, .jump 96, .dec 4 103 100,
  .inc 6 101, .inc 1 102, .jump 99, .dec 6 106 104, .inc 4 105, .jump 103,
  .dec 2 114 107, .inc 7 108, .dec 6 110 109, .jump 113, .dec 7 113 111, .inc 6 112,
  .jump 110, .jump 106, .dec 7 117 115, .inc 2 116, .jump 114, .dec 1 121 118,
  .inc 7 119, .inc 6 120, .jump 117, .dec 6 127 122, .inc 7 123, .dec 6 126 124,
  .inc 1 125, .jump 123, .jump 117, .dec 7 131 128, .inc 1 129, .inc 1 130,
  .jump 127, .dec 8 139 132, .inc 7 133, .dec 6 135 134, .jump 138, .dec 7 138 136]
def mid2 : List Instruction := [
  .inc 6 137, .jump 135, .jump 131, .dec 7 142 140, .inc 8 141, .jump 139,
  .dec 6 145 143, .inc 4 144, .jump 142, .dec 1 148 146, .inc 6 147, .jump 145,
  .dec 2 151 149, .inc 1 150, .jump 148, .dec 1 155 152, .inc 7 153, .inc 6 154,
  .jump 151, .dec 6 161 156, .inc 7 157, .dec 6 160 158, .inc 1 159, .jump 157,
  .jump 151, .dec 7 164 162, .inc 2 163, .jump 161, .dec 4 168 165, .inc 6 166,
  .inc 1 167, .jump 164, .dec 6 171 169, .inc 4 170, .jump 168, .dec 2 179 172,
  .inc 7 173, .dec 6 175 174, .jump 178, .dec 7 178 176, .inc 6 177, .jump 175,
  .jump 171, .dec 7 182 180, .inc 2 181, .jump 179, .dec 1 186 183, .inc 7 184]
def mid3 : List Instruction := [
  .inc 6 185, .jump 182, .dec 6 192 187, .inc 7 188, .dec 6 191 189, .inc 1 190,
  .jump 188, .jump 182, .dec 7 196 193, .inc 1 194, .inc 1 195, .jump 192,
  .dec 1 199 197, .inc 6 198, .jump 196, .dec 2 202 200, .inc 1 201, .jump 199,
  .dec 1 206 203, .inc 7 204, .inc 6 205, .jump 202, .dec 6 212 207, .inc 7 208,
  .dec 6 211 209, .inc 1 210, .jump 208, .jump 202, .dec 7 215 213, .inc 2 214,
  .jump 212, .dec 4 219 216, .inc 6 217, .inc 1 218, .jump 215, .dec 6 222 220,
  .inc 4 221, .jump 219, .dec 1 225 223, .inc 6 224, .jump 222, .dec 2 228 226,
  .inc 1 227, .jump 225, .dec 1 232 229, .inc 7 230, .inc 6 231, .jump 228]
def mid4 : List Instruction := [
  .dec 6 238 233, .inc 7 234, .dec 6 237 235, .inc 1 236, .jump 234, .jump 228,
  .dec 7 241 239, .inc 2 240, .jump 238, .dec 3 245 242, .inc 6 243, .inc 1 244,
  .jump 241, .dec 6 248 246, .inc 3 247, .jump 245, .dec 2 256 249, .inc 7 250,
  .dec 6 252 251, .jump 255, .dec 7 255 253, .inc 6 254, .jump 252, .jump 248,
  .dec 7 259 257, .inc 2 258, .jump 256, .dec 1 263 260, .inc 7 261, .inc 6 262,
  .jump 259, .dec 6 269 264, .inc 7 265, .dec 6 268 266, .inc 1 267, .jump 265,
  .jump 259, .dec 7 273 270, .inc 1 271, .inc 1 272, .jump 269, .dec 1 276 274,
  .inc 6 275, .jump 273, .dec 2 279 277, .inc 1 278, .jump 276, .dec 1 283 280]
def mid5 : List Instruction := [
  .inc 7 281, .inc 6 282, .jump 279, .dec 6 289 284, .inc 7 285, .dec 6 288 286,
  .inc 1 287, .jump 285, .jump 279, .dec 7 292 290, .inc 2 291, .jump 289,
  .dec 5 296 293, .inc 6 294, .inc 1 295, .jump 292, .dec 6 299 297, .inc 5 298,
  .jump 296, .dec 1 302 300, .inc 6 301, .jump 299, .dec 2 305 303, .inc 1 304,
  .jump 302, .dec 1 309 306, .inc 7 307, .inc 6 308, .jump 305, .dec 6 315 310,
  .inc 7 311, .dec 6 314 312, .inc 1 313, .jump 311, .jump 305, .dec 7 318 316,
  .inc 2 317, .jump 315, .dec 3 322 319, .inc 6 320, .inc 1 321, .jump 318,
  .dec 6 325 323, .inc 3 324, .jump 322, .dec 2 333 326, .inc 7 327, .dec 6 329 328]
def mid6 : List Instruction := [
  .jump 332, .dec 7 332 330, .inc 6 331, .jump 329, .jump 325, .dec 7 336 334,
  .inc 2 335, .jump 333, .dec 1 340 337, .inc 7 338, .inc 6 339, .jump 336,
  .dec 6 346 341, .inc 7 342, .dec 6 345 343, .inc 1 344, .jump 342, .jump 336,
  .dec 7 350 347, .inc 1 348, .inc 1 349, .jump 346, .dec 2 358 351, .inc 7 352,
  .dec 6 354 353, .jump 357, .dec 7 357 355, .inc 6 356, .jump 354, .jump 350,
  .dec 7 361 359, .inc 2 360, .jump 358, .dec 1 365 362, .inc 7 363, .inc 6 364,
  .jump 361, .dec 6 371 366, .inc 7 367, .dec 6 370 368, .inc 1 369, .jump 367,
  .jump 361, .dec 7 375 372, .inc 1 373, .inc 1 374, .jump 371, .dec 2 383 376]
def mid7 : List Instruction := [
  .inc 7 377, .dec 6 379 378, .jump 382, .dec 7 382 380, .inc 6 381, .jump 379,
  .jump 375, .dec 7 386 384, .inc 2 385, .jump 383, .dec 1 390 387, .inc 7 388,
  .inc 6 389, .jump 386, .dec 6 396 391, .inc 7 392, .dec 6 395 393, .inc 1 394,
  .jump 392, .jump 386, .dec 7 400 397, .inc 1 398, .inc 1 399, .jump 396,
  .dec 1 403 401, .inc 6 402, .jump 400, .dec 2 406 404, .inc 1 405, .jump 403,
  .dec 1 410 407, .inc 7 408, .inc 6 409, .jump 406, .dec 6 416 411, .inc 7 412,
  .dec 6 415 413, .inc 1 414, .jump 412, .jump 406, .dec 7 419 417, .inc 2 418,
  .jump 416, .dec 4 423 420, .inc 6 421, .inc 1 422, .jump 419, .dec 6 426 424]
def mid8 : List Instruction := [
  .inc 4 425, .jump 423, .dec 1 429 427, .inc 6 428, .jump 426, .dec 2 432 430,
  .inc 1 431, .jump 429, .dec 1 436 433, .inc 7 434, .inc 6 435, .jump 432,
  .dec 6 442 437, .inc 7 438, .dec 6 441 439, .inc 1 440, .jump 438, .jump 432,
  .dec 7 445 443, .inc 2 444, .jump 442, .dec 5 449 446, .inc 6 447, .inc 1 448,
  .jump 445, .dec 6 452 450, .inc 5 451, .jump 449, .dec 2 460 453, .inc 7 454,
  .dec 6 456 455, .jump 459, .dec 7 459 457, .inc 6 458, .jump 456, .jump 452,
  .dec 7 463 461, .inc 2 462, .jump 460, .dec 1 467 464, .inc 7 465, .inc 6 466,
  .jump 463, .dec 6 473 468, .inc 7 469, .dec 6 472 470, .inc 1 471, .jump 469]
def mid9 : List Instruction := [
  .jump 463, .dec 7 477 474, .inc 1 475, .inc 1 476, .jump 473, .inc 1 478,
  .dec 1 481 479, .inc 6 480, .jump 478, .dec 2 484 482, .inc 1 483, .jump 481,
  .dec 1 488 485, .inc 7 486, .inc 6 487, .jump 484, .dec 6 494 489, .inc 7 490,
  .dec 6 493 491, .inc 1 492, .jump 490, .jump 484, .dec 7 497 495, .inc 2 496,
  .jump 494, .dec 5 501 498, .inc 6 499, .inc 1 500, .jump 497, .dec 6 504 502,
  .inc 5 503, .jump 501, .dec 2 512 505, .inc 7 506, .dec 6 508 507, .jump 511,
  .dec 7 511 509, .inc 6 510, .jump 508, .jump 504, .dec 7 515 513, .inc 2 514,
  .jump 512, .dec 1 519 516, .inc 7 517, .inc 6 518, .jump 515, .dec 6 525 520]
def mid10 : List Instruction := [
  .inc 7 521, .dec 6 524 522, .inc 1 523, .jump 521, .jump 515, .dec 7 529 526,
  .inc 1 527, .inc 1 528, .jump 525, .inc 1 530, .dec 1 533 531, .inc 6 532,
  .jump 530, .dec 2 536 534, .inc 1 535, .jump 533, .dec 1 540 537, .inc 7 538,
  .inc 6 539, .jump 536, .dec 6 546 541, .inc 7 542, .dec 6 545 543, .inc 1 544,
  .jump 542, .jump 536, .dec 7 549 547, .inc 2 548, .jump 546, .inc 1 550,
  .dec 1 553 551, .inc 6 552, .jump 550, .dec 2 556 554, .inc 1 555, .jump 553,
  .dec 1 560 557, .inc 7 558, .inc 6 559, .jump 556, .dec 6 566 561, .inc 7 562,
  .dec 6 565 563, .inc 1 564, .jump 562, .jump 556, .dec 7 569 567, .inc 2 568]
def mid11 : List Instruction := [
  .jump 566, .dec 1 572 570, .inc 6 571, .jump 569, .dec 2 575 573, .inc 1 574,
  .jump 572, .dec 1 579 576, .inc 7 577, .inc 6 578, .jump 575, .dec 6 585 580,
  .inc 7 581, .dec 6 584 582, .inc 1 583, .jump 581, .jump 575, .dec 7 588 586,
  .inc 2 587, .jump 585, .dec 4 592 589, .inc 6 590, .inc 1 591, .jump 588,
  .dec 6 595 593, .inc 4 594, .jump 592, .dec 2 603 596, .inc 7 597, .dec 6 599 598,
  .jump 602, .dec 7 602 600, .inc 6 601, .jump 599, .jump 595, .dec 7 606 604,
  .inc 2 605, .jump 603, .dec 1 610 607, .inc 7 608, .inc 6 609, .jump 606,
  .dec 6 616 611, .inc 7 612, .dec 6 615 613, .inc 1 614, .jump 612, .jump 606]
def mid12 : List Instruction := [
  .dec 7 620 617, .inc 1 618, .inc 1 619, .jump 616, .inc 1 621, .dec 1 624 622,
  .inc 6 623, .jump 621, .dec 2 627 625, .inc 1 626, .jump 624, .dec 1 631 628,
  .inc 7 629, .inc 6 630, .jump 627, .dec 6 637 632, .inc 7 633, .dec 6 636 634,
  .inc 1 635, .jump 633, .jump 627, .dec 7 640 638, .inc 2 639, .jump 637,
  .dec 5 644 641, .inc 6 642, .inc 1 643, .jump 640, .dec 6 647 645, .inc 5 646,
  .jump 644, .dec 2 655 648, .inc 7 649, .dec 6 651 650, .jump 654, .dec 7 654 652,
  .inc 6 653, .jump 651, .jump 647, .dec 7 658 656, .inc 2 657, .jump 655,
  .dec 1 662 659, .inc 7 660, .inc 6 661, .jump 658, .dec 6 668 663, .inc 7 664]
def mid13 : List Instruction := [
  .dec 6 667 665, .inc 1 666, .jump 664, .jump 658, .dec 7 672 669, .inc 1 670,
  .inc 1 671, .jump 668, .inc 1 673, .dec 2 681 674, .inc 7 675, .dec 6 677 676,
  .jump 680, .dec 7 680 678, .inc 6 679, .jump 677, .jump 673, .dec 7 684 682,
  .inc 2 683, .jump 681, .dec 1 688 685, .inc 7 686, .inc 6 687, .jump 684,
  .dec 6 694 689, .inc 7 690, .dec 6 693 691, .inc 1 692, .jump 690, .jump 684,
  .dec 7 698 695, .inc 1 696, .inc 1 697, .jump 694, .inc 1 699, .dec 2 707 700,
  .inc 7 701, .dec 6 703 702, .jump 706, .dec 7 706 704, .inc 6 705, .jump 703,
  .jump 699, .dec 7 710 708, .inc 2 709, .jump 707, .dec 1 714 711, .inc 7 712]
def mid14 : List Instruction := [
  .inc 6 713, .jump 710, .dec 6 720 715, .inc 7 716, .dec 6 719 717, .inc 1 718,
  .jump 716, .jump 710, .dec 7 724 721, .inc 1 722, .inc 1 723, .jump 720,
  .dec 1 727 725, .inc 6 726, .jump 724, .dec 2 730 728, .inc 1 729, .jump 727,
  .dec 1 734 731, .inc 7 732, .inc 6 733, .jump 730, .dec 6 740 735, .inc 7 736,
  .dec 6 739 737, .inc 1 738, .jump 736, .jump 730, .dec 7 743 741, .inc 2 742,
  .jump 740, .inc 1 744, .inc 1 745, .inc 1 746, .dec 1 749 747, .inc 6 748,
  .jump 746, .dec 2 752 750, .inc 1 751, .jump 749, .dec 1 756 753, .inc 7 754,
  .inc 6 755, .jump 752, .dec 6 762 757, .inc 7 758, .dec 6 761 759, .inc 1 760]
def mid15 : List Instruction := [
  .jump 758, .jump 752, .dec 7 765 763, .inc 2 764, .jump 762, .dec 2 773 766,
  .inc 7 767, .dec 6 769 768, .jump 772, .dec 7 772 770, .inc 6 771, .jump 769,
  .jump 765, .dec 7 776 774, .inc 2 775, .jump 773, .dec 1 780 777, .inc 7 778,
  .inc 6 779, .jump 776, .dec 6 786 781, .inc 7 782, .dec 6 785 783, .inc 1 784,
  .jump 782, .jump 776, .dec 7 790 787, .inc 1 788, .inc 1 789, .jump 786,
  .inc 1 791, .dec 1 794 792, .inc 6 793, .jump 791, .dec 2 797 795, .inc 1 796,
  .jump 794, .dec 1 801 798, .inc 7 799, .inc 6 800, .jump 797, .dec 6 807 802,
  .inc 7 803, .dec 6 806 804, .inc 1 805, .jump 803, .jump 797, .dec 7 810 808]
def mid16 : List Instruction := [
  .inc 2 809, .jump 807, .dec 2 818 811, .inc 7 812, .dec 6 814 813, .jump 817,
  .dec 7 817 815, .inc 6 816, .jump 814, .jump 810, .dec 7 821 819, .inc 2 820,
  .jump 818, .dec 1 825 822, .inc 7 823, .inc 6 824, .jump 821, .dec 6 831 826,
  .inc 7 827, .dec 6 830 828, .inc 1 829, .jump 827, .jump 821, .dec 7 835 832,
  .inc 1 833, .inc 1 834, .jump 831, .inc 1 836, .dec 1 839 837, .inc 6 838,
  .jump 836, .dec 2 842 840, .inc 1 841, .jump 839, .dec 1 846 843, .inc 7 844,
  .inc 6 845, .jump 842, .dec 6 852 847, .inc 7 848, .dec 6 851 849, .inc 1 850,
  .jump 848, .jump 842, .dec 7 855 853, .inc 2 854, .jump 852, .dec 3 859 856]
def mid17 : List Instruction := [
  .inc 6 857, .inc 1 858, .jump 855, .dec 6 862 860, .inc 3 861, .jump 859,
  .dec 2 870 863, .inc 7 864, .dec 6 866 865, .jump 869, .dec 7 869 867, .inc 6 868,
  .jump 866, .jump 862, .dec 7 873 871, .inc 2 872, .jump 870, .dec 1 877 874,
  .inc 7 875, .inc 6 876, .jump 873, .dec 6 883 878, .inc 7 879, .dec 6 882 880,
  .inc 1 881, .jump 879, .jump 873, .dec 7 887 884, .inc 1 885, .inc 1 886,
  .jump 883, .inc 1 888, .dec 1 891 889, .inc 6 890, .jump 888, .dec 2 894 892,
  .inc 1 893, .jump 891, .dec 1 898 895, .inc 7 896, .inc 6 897, .jump 894,
  .dec 6 904 899, .inc 7 900, .dec 6 903 901, .inc 1 902, .jump 900, .jump 894]
def mid18 : List Instruction := [
  .dec 7 907 905, .inc 2 906, .jump 904, .dec 4 911 908, .inc 6 909, .inc 1 910,
  .jump 907, .dec 6 914 912, .inc 4 913, .jump 911, .dec 2 922 915, .inc 7 916,
  .dec 6 918 917, .jump 921, .dec 7 921 919, .inc 6 920, .jump 918, .jump 914,
  .dec 7 925 923, .inc 2 924, .jump 922, .dec 1 929 926, .inc 7 927, .inc 6 928,
  .jump 925, .dec 6 935 930, .inc 7 931, .dec 6 934 932, .inc 1 933, .jump 931,
  .jump 925, .dec 7 939 936, .inc 1 937, .inc 1 938, .jump 935, .inc 1 940,
  .dec 1 943 941, .inc 6 942, .jump 940, .dec 2 946 944, .inc 1 945, .jump 943,
  .dec 1 950 947, .inc 7 948, .inc 6 949, .jump 946, .dec 6 956 951, .inc 7 952]
def mid19 : List Instruction := [
  .dec 6 955 953, .inc 1 954, .jump 952, .jump 946, .dec 7 959 957, .inc 2 958,
  .jump 956, .dec 5 963 960, .inc 6 961, .inc 1 962, .jump 959, .dec 6 966 964,
  .inc 5 965, .jump 963, .dec 2 974 967, .inc 7 968, .dec 6 970 969, .jump 973,
  .dec 7 973 971, .inc 6 972, .jump 970, .jump 966, .dec 7 977 975, .inc 2 976,
  .jump 974, .dec 1 981 978, .inc 7 979, .inc 6 980, .jump 977, .dec 6 987 982,
  .inc 7 983, .dec 6 986 984, .inc 1 985, .jump 983, .jump 977, .dec 7 991 988,
  .inc 1 989, .inc 1 990, .jump 987, .inc 1 992, .dec 1 995 993, .inc 6 994,
  .jump 992, .dec 2 998 996, .inc 1 997, .jump 995, .dec 1 1002 999, .inc 7 1000]
def mid20 : List Instruction := [
  .inc 6 1001, .jump 998, .dec 6 1008 1003, .inc 7 1004, .dec 6 1007 1005, .inc 1 1006,
  .jump 1004, .jump 998, .dec 7 1011 1009, .inc 2 1010, .jump 1008, .dec 3 1015 1012,
  .inc 6 1013, .inc 1 1014, .jump 1011, .dec 6 1018 1016, .inc 3 1017, .jump 1015,
  .dec 1 1021 1019, .inc 6 1020, .jump 1018, .dec 2 1024 1022, .inc 1 1023, .jump 1021,
  .dec 1 1028 1025, .inc 7 1026, .inc 6 1027, .jump 1024, .dec 6 1034 1029, .inc 7 1030,
  .dec 6 1033 1031, .inc 1 1032, .jump 1030, .jump 1024, .dec 7 1037 1035, .inc 2 1036,
  .jump 1034, .dec 5 1041 1038, .inc 6 1039, .inc 1 1040, .jump 1037, .dec 6 1044 1042,
  .inc 5 1043, .jump 1041, .dec 1 1047 1045, .inc 6 1046, .jump 1044, .dec 2 1050 1048]
def mid21 : List Instruction := [
  .inc 1 1049, .jump 1047, .dec 1 1054 1051, .inc 7 1052, .inc 6 1053, .jump 1050,
  .dec 6 1060 1055, .inc 7 1056, .dec 6 1059 1057, .inc 1 1058, .jump 1056, .jump 1050,
  .dec 7 1063 1061, .inc 2 1062, .jump 1060, .dec 5 1067 1064, .inc 6 1065, .inc 1 1066,
  .jump 1063, .dec 6 1070 1068, .inc 5 1069, .jump 1067, .dec 2 1078 1071, .inc 7 1072,
  .dec 6 1074 1073, .jump 1077, .dec 7 1077 1075, .inc 6 1076, .jump 1074, .jump 1070,
  .dec 7 1081 1079, .inc 2 1080, .jump 1078, .dec 1 1085 1082, .inc 7 1083, .inc 6 1084,
  .jump 1081, .dec 6 1091 1086, .inc 7 1087, .dec 6 1090 1088, .inc 1 1089, .jump 1087,
  .jump 1081, .dec 7 1095 1092, .inc 1 1093, .inc 1 1094, .jump 1091, .inc 1 1096]
def mid22 : List Instruction := [
  .inc 1 1097, .dec 2 1105 1098, .inc 7 1099, .dec 6 1101 1100, .jump 1104, .dec 7 1104 1102,
  .inc 6 1103, .jump 1101, .jump 1097, .dec 7 1108 1106, .inc 2 1107, .jump 1105,
  .dec 1 1112 1109, .inc 7 1110, .inc 6 1111, .jump 1108, .dec 6 1118 1113, .inc 7 1114,
  .dec 6 1117 1115, .inc 1 1116, .jump 1114, .jump 1108, .dec 7 1122 1119, .inc 1 1120,
  .inc 1 1121, .jump 1118, .inc 1 1123, .dec 1 1126 1124, .inc 6 1125, .jump 1123,
  .dec 2 1129 1127, .inc 1 1128, .jump 1126, .dec 1 1133 1130, .inc 7 1131, .inc 6 1132,
  .jump 1129, .dec 6 1139 1134, .inc 7 1135, .dec 6 1138 1136, .inc 1 1137, .jump 1135,
  .jump 1129, .dec 7 1142 1140, .inc 2 1141, .jump 1139, .dec 4 1146 1143, .inc 6 1144]
def mid23 : List Instruction := [
  .inc 1 1145, .jump 1142, .dec 6 1149 1147, .inc 4 1148, .jump 1146, .dec 1 1152 1150,
  .inc 6 1151, .jump 1149, .dec 2 1155 1153, .inc 1 1154, .jump 1152, .dec 1 1159 1156,
  .inc 7 1157, .inc 6 1158, .jump 1155, .dec 6 1165 1160, .inc 7 1161, .dec 6 1164 1162,
  .inc 1 1163, .jump 1161, .jump 1155, .dec 7 1168 1166, .inc 2 1167, .jump 1165,
  .dec 5 1172 1169, .inc 6 1170, .inc 1 1171, .jump 1168, .dec 6 1175 1173, .inc 5 1174,
  .jump 1172, .dec 2 1183 1176, .inc 7 1177, .dec 6 1179 1178, .jump 1182, .dec 7 1182 1180,
  .inc 6 1181, .jump 1179, .jump 1175, .dec 7 1186 1184, .inc 2 1185, .jump 1183,
  .dec 1 1190 1187, .inc 7 1188, .inc 6 1189, .jump 1186, .dec 6 1196 1191, .inc 7 1192]
def mid24 : List Instruction := [
  .dec 6 1195 1193, .inc 1 1194, .jump 1192, .jump 1186, .dec 7 1200 1197, .inc 1 1198,
  .inc 1 1199, .jump 1196, .inc 1 1201, .dec 2 1209 1202, .inc 7 1203, .dec 6 1205 1204,
  .jump 1208, .dec 7 1208 1206, .inc 6 1207, .jump 1205, .jump 1201, .dec 7 1212 1210,
  .inc 2 1211, .jump 1209, .dec 1 1216 1213, .inc 7 1214, .inc 6 1215, .jump 1212,
  .dec 6 1222 1217, .inc 7 1218, .dec 6 1221 1219, .inc 1 1220, .jump 1218, .jump 1212,
  .dec 7 1226 1223, .inc 1 1224, .inc 1 1225, .jump 1222, .inc 1 1227, .dec 2 1235 1228,
  .inc 7 1229, .dec 6 1231 1230, .jump 1234, .dec 7 1234 1232, .inc 6 1233, .jump 1231,
  .jump 1227, .dec 7 1238 1236, .inc 2 1237, .jump 1235, .dec 1 1242 1239, .inc 7 1240]
def mid25 : List Instruction := [
  .inc 6 1241, .jump 1238, .dec 6 1248 1243, .inc 7 1244, .dec 6 1247 1245, .inc 1 1246,
  .jump 1244, .jump 1238, .dec 7 1252 1249, .inc 1 1250, .inc 1 1251, .jump 1248,
  .inc 1 1253, .dec 1 1256 1254, .inc 6 1255, .jump 1253, .dec 2 1259 1257, .inc 1 1258,
  .jump 1256, .dec 1 1263 1260, .inc 7 1261, .inc 6 1262, .jump 1259, .dec 6 1269 1264,
  .inc 7 1265, .dec 6 1268 1266, .inc 1 1267, .jump 1265, .jump 1259, .dec 7 1272 1270,
  .inc 2 1271, .jump 1269, .dec 3 1276 1273, .inc 6 1274, .inc 1 1275, .jump 1272,
  .dec 6 1279 1277, .inc 3 1278, .jump 1276, .dec 1 1282 1280, .inc 6 1281, .jump 1279,
  .dec 2 1285 1283, .inc 1 1284, .jump 1282, .dec 1 1289 1286, .inc 7 1287, .inc 6 1288]
def mid26 : List Instruction := [
  .jump 1285, .dec 6 1295 1290, .inc 7 1291, .dec 6 1294 1292, .inc 1 1293, .jump 1291,
  .jump 1285, .dec 7 1298 1296, .inc 2 1297, .jump 1295, .dec 5 1302 1299, .inc 6 1300,
  .inc 1 1301, .jump 1298, .dec 6 1305 1303, .inc 5 1304, .jump 1302, .dec 2 1313 1306,
  .inc 7 1307, .dec 6 1309 1308, .jump 1312, .dec 7 1312 1310, .inc 6 1311, .jump 1309,
  .jump 1305, .dec 7 1316 1314, .inc 2 1315, .jump 1313, .dec 1 1320 1317, .inc 7 1318,
  .inc 6 1319, .jump 1316, .dec 6 1326 1321, .inc 7 1322, .dec 6 1325 1323, .inc 1 1324,
  .jump 1322, .jump 1316, .dec 7 1330 1327, .inc 1 1328, .inc 1 1329, .jump 1326,
  .inc 1 1331, .dec 1 1334 1332, .inc 6 1333, .jump 1331, .dec 2 1337 1335, .inc 1 1336]
def mid27 : List Instruction := [
  .jump 1334, .dec 1 1341 1338, .inc 7 1339, .inc 6 1340, .jump 1337, .dec 6 1347 1342,
  .inc 7 1343, .dec 6 1346 1344, .inc 1 1345, .jump 1343, .jump 1337, .dec 7 1350 1348,
  .inc 2 1349, .jump 1347, .dec 4 1354 1351, .inc 6 1352, .inc 1 1353, .jump 1350,
  .dec 6 1357 1355, .inc 4 1356, .jump 1354, .dec 1 1360 1358, .inc 6 1359, .jump 1357,
  .dec 2 1363 1361, .inc 1 1362, .jump 1360, .dec 1 1367 1364, .inc 7 1365, .inc 6 1366,
  .jump 1363, .dec 6 1373 1368, .inc 7 1369, .dec 6 1372 1370, .inc 1 1371, .jump 1369,
  .jump 1363, .dec 7 1376 1374, .inc 2 1375, .jump 1373, .dec 3 1380 1377, .inc 6 1378,
  .inc 1 1379, .jump 1376, .dec 6 1383 1381, .inc 3 1382, .jump 1380, .dec 2 1391 1384]
def mid28 : List Instruction := [
  .inc 7 1385, .dec 6 1387 1386, .jump 1390, .dec 7 1390 1388, .inc 6 1389, .jump 1387,
  .jump 1383, .dec 7 1394 1392, .inc 2 1393, .jump 1391, .dec 1 1398 1395, .inc 7 1396,
  .inc 6 1397, .jump 1394, .dec 6 1404 1399, .inc 7 1400, .dec 6 1403 1401, .inc 1 1402,
  .jump 1400, .jump 1394, .dec 7 1408 1405, .inc 1 1406, .inc 1 1407, .jump 1404,
  .inc 1 1409, .dec 1 1412 1410, .inc 6 1411, .jump 1409, .dec 2 1415 1413, .inc 1 1414,
  .jump 1412, .dec 1 1419 1416, .inc 7 1417, .inc 6 1418, .jump 1415, .dec 6 1425 1420,
  .inc 7 1421, .dec 6 1424 1422, .inc 1 1423, .jump 1421, .jump 1415, .dec 7 1428 1426,
  .inc 2 1427, .jump 1425, .dec 4 1432 1429, .inc 6 1430, .inc 1 1431, .jump 1428]
def mid29 : List Instruction := [
  .dec 6 1435 1433, .inc 4 1434, .jump 1432, .dec 1 1438 1436, .inc 6 1437, .jump 1435,
  .dec 2 1441 1439, .inc 1 1440, .jump 1438, .dec 1 1445 1442, .inc 7 1443, .inc 6 1444,
  .jump 1441, .dec 6 1451 1446, .inc 7 1447, .dec 6 1450 1448, .inc 1 1449, .jump 1447,
  .jump 1441, .dec 7 1454 1452, .inc 2 1453, .jump 1451, .dec 5 1458 1455, .inc 6 1456,
  .inc 1 1457, .jump 1454, .dec 6 1461 1459, .inc 5 1460, .jump 1458, .dec 2 1469 1462,
  .inc 7 1463, .dec 6 1465 1464, .jump 1468, .dec 7 1468 1466, .inc 6 1467, .jump 1465,
  .jump 1461, .dec 7 1472 1470, .inc 2 1471, .jump 1469, .dec 1 1476 1473, .inc 7 1474,
  .inc 6 1475, .jump 1472, .dec 6 1482 1477, .inc 7 1478, .dec 6 1481 1479, .inc 1 1480]
def mid30 : List Instruction := [
  .jump 1478, .jump 1472, .dec 7 1486 1483, .inc 1 1484, .inc 1 1485, .jump 1482,
  .inc 1 1487, .dec 2 1495 1488, .inc 7 1489, .dec 6 1491 1490, .jump 1494, .dec 7 1494 1492,
  .inc 6 1493, .jump 1491, .jump 1487, .dec 7 1498 1496, .inc 2 1497, .jump 1495,
  .dec 1 1502 1499, .inc 7 1500, .inc 6 1501, .jump 1498, .dec 6 1508 1503, .inc 7 1504,
  .dec 6 1507 1505, .inc 1 1506, .jump 1504, .jump 1498, .dec 7 1512 1509, .inc 1 1510,
  .inc 1 1511, .jump 1508, .inc 1 1513, .dec 2 1521 1514, .inc 7 1515, .dec 6 1517 1516,
  .jump 1520, .dec 7 1520 1518, .inc 6 1519, .jump 1517, .jump 1513, .dec 7 1524 1522,
  .inc 2 1523, .jump 1521, .dec 1 1528 1525, .inc 7 1526, .inc 6 1527, .jump 1524]
def mid31 : List Instruction := [
  .dec 6 1534 1529, .inc 7 1530, .dec 6 1533 1531, .inc 1 1532, .jump 1530, .jump 1524,
  .dec 7 1538 1535, .inc 1 1536, .inc 1 1537, .jump 1534, .dec 1 1541 1539, .inc 6 1540,
  .jump 1538, .dec 2 1544 1542, .inc 1 1543, .jump 1541, .dec 1 1548 1545, .inc 7 1546,
  .inc 6 1547, .jump 1544, .dec 6 1554 1549, .inc 7 1550, .dec 6 1553 1551, .inc 1 1552,
  .jump 1550, .jump 1544, .dec 7 1557 1555, .inc 2 1556, .jump 1554, .dec 4 1561 1558,
  .inc 6 1559, .inc 1 1560, .jump 1557, .dec 6 1564 1562, .inc 4 1563, .jump 1561,
  .dec 1 1567 1565, .inc 6 1566, .jump 1564, .dec 2 1570 1568, .inc 1 1569, .jump 1567,
  .dec 1 1574 1571, .inc 7 1572, .inc 6 1573, .jump 1570, .dec 6 1580 1575, .inc 7 1576]
def mid32 : List Instruction := [
  .dec 6 1579 1577, .inc 1 1578, .jump 1576, .jump 1570, .dec 7 1583 1581, .inc 2 1582,
  .jump 1580, .dec 3 1587 1584, .inc 6 1585, .inc 1 1586, .jump 1583, .dec 6 1590 1588,
  .inc 3 1589, .jump 1587, .dec 2 1598 1591, .inc 7 1592, .dec 6 1594 1593, .jump 1597,
  .dec 7 1597 1595, .inc 6 1596, .jump 1594, .jump 1590, .dec 7 1601 1599, .inc 2 1600,
  .jump 1598, .dec 1 1605 1602, .inc 7 1603, .inc 6 1604, .jump 1601, .dec 6 1611 1606,
  .inc 7 1607, .dec 6 1610 1608, .inc 1 1609, .jump 1607, .jump 1601, .dec 7 1615 1612,
  .inc 1 1613, .inc 1 1614, .jump 1611, .inc 1 1616, .dec 1 1619 1617, .inc 6 1618,
  .jump 1616, .dec 2 1622 1620, .inc 1 1621, .jump 1619, .dec 1 1626 1623, .inc 7 1624]
def mid33 : List Instruction := [
  .inc 6 1625, .jump 1622, .dec 6 1632 1627, .inc 7 1628, .dec 6 1631 1629, .inc 1 1630,
  .jump 1628, .jump 1622, .dec 7 1635 1633, .inc 2 1634, .jump 1632, .dec 3 1639 1636,
  .inc 6 1637, .inc 1 1638, .jump 1635, .dec 6 1642 1640, .inc 3 1641, .jump 1639,
  .dec 1 1645 1643, .inc 6 1644, .jump 1642, .dec 2 1648 1646, .inc 1 1647, .jump 1645,
  .dec 1 1652 1649, .inc 7 1650, .inc 6 1651, .jump 1648, .dec 6 1658 1653, .inc 7 1654,
  .dec 6 1657 1655, .inc 1 1656, .jump 1654, .jump 1648, .dec 7 1661 1659, .inc 2 1660,
  .jump 1658, .dec 5 1665 1662, .inc 6 1663, .inc 1 1664, .jump 1661, .dec 6 1668 1666,
  .inc 5 1667, .jump 1665, .dec 2 1676 1669, .inc 7 1670, .dec 6 1672 1671, .jump 1675]
def mid34 : List Instruction := [
  .dec 7 1675 1673, .inc 6 1674, .jump 1672, .jump 1668, .dec 7 1679 1677, .inc 2 1678,
  .jump 1676, .dec 1 1683 1680, .inc 7 1681, .inc 6 1682, .jump 1679, .dec 6 1689 1684,
  .inc 7 1685, .dec 6 1688 1686, .inc 1 1687, .jump 1685, .jump 1679, .dec 7 1693 1690,
  .inc 1 1691, .inc 1 1692, .jump 1689, .inc 1 1694, .dec 1 1697 1695, .inc 6 1696,
  .jump 1694, .dec 2 1700 1698, .inc 1 1699, .jump 1697, .dec 1 1704 1701, .inc 7 1702,
  .inc 6 1703, .jump 1700, .dec 6 1710 1705, .inc 7 1706, .dec 6 1709 1707, .inc 1 1708,
  .jump 1706, .jump 1700, .dec 7 1713 1711, .inc 2 1712, .jump 1710, .dec 4 1717 1714,
  .inc 6 1715, .inc 1 1716, .jump 1713, .dec 6 1720 1718, .inc 4 1719, .jump 1717]
def mid35 : List Instruction := [
  .dec 1 1723 1721, .inc 6 1722, .jump 1720, .dec 2 1726 1724, .inc 1 1725, .jump 1723,
  .dec 1 1730 1727, .inc 7 1728, .inc 6 1729, .jump 1726, .dec 6 1736 1731, .inc 7 1732,
  .dec 6 1735 1733, .inc 1 1734, .jump 1732, .jump 1726, .dec 7 1739 1737, .inc 2 1738,
  .jump 1736, .dec 5 1743 1740, .inc 6 1741, .inc 1 1742, .jump 1739, .dec 6 1746 1744,
  .inc 5 1745, .jump 1743, .dec 2 1754 1747, .inc 7 1748, .dec 6 1750 1749, .jump 1753,
  .dec 7 1753 1751, .inc 6 1752, .jump 1750, .jump 1746, .dec 7 1757 1755, .inc 2 1756,
  .jump 1754, .dec 1 1761 1758, .inc 7 1759, .inc 6 1760, .jump 1757, .dec 6 1767 1762,
  .inc 7 1763, .dec 6 1766 1764, .inc 1 1765, .jump 1763, .jump 1757, .dec 7 1771 1768]
def mid36 : List Instruction := [
  .inc 1 1769, .inc 1 1770, .jump 1767, .inc 1 1772, .dec 2 1780 1773, .inc 7 1774,
  .dec 6 1776 1775, .jump 1779, .dec 7 1779 1777, .inc 6 1778, .jump 1776, .jump 1772,
  .dec 7 1783 1781, .inc 2 1782, .jump 1780, .dec 1 1787 1784, .inc 7 1785, .inc 6 1786,
  .jump 1783, .dec 6 1793 1788, .inc 7 1789, .dec 6 1792 1790, .inc 1 1791, .jump 1789,
  .jump 1783, .dec 7 1797 1794, .inc 1 1795, .inc 1 1796, .jump 1793, .inc 1 1798,
  .dec 2 1806 1799, .inc 7 1800, .dec 6 1802 1801, .jump 1805, .dec 7 1805 1803, .inc 6 1804,
  .jump 1802, .jump 1798, .dec 7 1809 1807, .inc 2 1808, .jump 1806, .dec 1 1813 1810,
  .inc 7 1811, .inc 6 1812, .jump 1809, .dec 6 1819 1814, .inc 7 1815, .dec 6 1818 1816]
def mid37 : List Instruction := [
  .inc 1 1817, .jump 1815, .jump 1809, .dec 7 1823 1820, .inc 1 1821, .inc 1 1822,
  .jump 1819, .dec 1 1826 1824, .inc 6 1825, .jump 1823, .dec 2 1829 1827, .inc 1 1828,
  .jump 1826, .dec 1 1833 1830, .inc 7 1831, .inc 6 1832, .jump 1829, .dec 6 1839 1834,
  .inc 7 1835, .dec 6 1838 1836, .inc 1 1837, .jump 1835, .jump 1829, .dec 7 1842 1840,
  .inc 2 1841, .jump 1839, .dec 5 1846 1843, .inc 6 1844, .inc 1 1845, .jump 1842,
  .dec 6 1849 1847, .inc 5 1848, .jump 1846, .dec 1 1852 1850, .inc 6 1851, .jump 1849,
  .dec 2 1855 1853, .inc 1 1854, .jump 1852, .dec 1 1859 1856, .inc 7 1857, .inc 6 1858,
  .jump 1855, .dec 6 1865 1860, .inc 7 1861, .dec 6 1864 1862, .inc 1 1863, .jump 1861]
def mid38 : List Instruction := [
  .jump 1855, .dec 7 1868 1866, .inc 2 1867, .jump 1865, .dec 4 1872 1869, .inc 6 1870,
  .inc 1 1871, .jump 1868, .dec 6 1875 1873, .inc 4 1874, .jump 1872, .dec 1 1878 1876,
  .inc 6 1877, .jump 1875, .dec 2 1881 1879, .inc 1 1880, .jump 1878, .dec 1 1885 1882,
  .inc 7 1883, .inc 6 1884, .jump 1881, .dec 6 1891 1886, .inc 7 1887, .dec 6 1890 1888,
  .inc 1 1889, .jump 1887, .jump 1881, .dec 7 1894 1892, .inc 2 1893, .jump 1891,
  .dec 5 1898 1895, .inc 6 1896, .inc 1 1897, .jump 1894, .dec 6 1901 1899, .inc 5 1900,
  .jump 1898, .dec 2 1909 1902, .inc 7 1903, .dec 6 1905 1904, .jump 1908, .dec 7 1908 1906,
  .inc 6 1907, .jump 1905, .jump 1901, .dec 7 1912 1910, .inc 2 1911, .jump 1909]
def mid39 : List Instruction := [
  .dec 1 1916 1913, .inc 7 1914, .inc 6 1915, .jump 1912, .dec 6 1922 1917, .inc 7 1918,
  .dec 6 1921 1919, .inc 1 1920, .jump 1918, .jump 1912, .dec 7 1926 1923, .inc 1 1924,
  .inc 1 1925, .jump 1922, .inc 1 1927, .inc 1 1928, .dec 2 1936 1929, .inc 7 1930,
  .dec 6 1932 1931, .jump 1935, .dec 7 1935 1933, .inc 6 1934, .jump 1932, .jump 1928,
  .dec 7 1939 1937, .inc 2 1938, .jump 1936, .dec 1 1943 1940, .inc 7 1941, .inc 6 1942,
  .jump 1939, .dec 6 1949 1944, .inc 7 1945, .dec 6 1948 1946, .inc 1 1947, .jump 1945,
  .jump 1939, .dec 7 1953 1950, .inc 1 1951, .inc 1 1952, .jump 1949, .inc 1 1954,
  .dec 1 1957 1955, .inc 6 1956, .jump 1954, .dec 2 1960 1958, .inc 1 1959, .jump 1957]
def mid40 : List Instruction := [
  .dec 1 1964 1961, .inc 7 1962, .inc 6 1963, .jump 1960, .dec 6 1970 1965, .inc 7 1966,
  .dec 6 1969 1967, .inc 1 1968, .jump 1966, .jump 1960, .dec 7 1973 1971, .inc 2 1972,
  .jump 1970, .dec 4 1977 1974, .inc 6 1975, .inc 1 1976, .jump 1973, .dec 6 1980 1978,
  .inc 4 1979, .jump 1977, .dec 1 1983 1981, .inc 6 1982, .jump 1980, .dec 2 1986 1984,
  .inc 1 1985, .jump 1983, .dec 1 1990 1987, .inc 7 1988, .inc 6 1989, .jump 1986,
  .dec 6 1996 1991, .inc 7 1992, .dec 6 1995 1993, .inc 1 1994, .jump 1992, .jump 1986,
  .dec 7 1999 1997, .inc 2 1998, .jump 1996, .dec 4 2003 2000, .inc 6 2001, .inc 1 2002,
  .jump 1999, .dec 6 2006 2004, .inc 4 2005, .jump 2003, .dec 1 2009 2007, .inc 6 2008]
def mid41 : List Instruction := [
  .jump 2006, .dec 2 2012 2010, .inc 1 2011, .jump 2009, .dec 1 2016 2013, .inc 7 2014,
  .inc 6 2015, .jump 2012, .dec 6 2022 2017, .inc 7 2018, .dec 6 2021 2019, .inc 1 2020,
  .jump 2018, .jump 2012, .dec 7 2025 2023, .inc 2 2024, .jump 2022, .dec 5 2029 2026,
  .inc 6 2027, .inc 1 2028, .jump 2025, .dec 6 2032 2030, .inc 5 2031, .jump 2029,
  .dec 2 2040 2033, .inc 7 2034, .dec 6 2036 2035, .jump 2039, .dec 7 2039 2037, .inc 6 2038,
  .jump 2036, .jump 2032, .dec 7 2043 2041, .inc 2 2042, .jump 2040, .dec 1 2047 2044,
  .inc 7 2045, .inc 6 2046, .jump 2043, .dec 6 2053 2048, .inc 7 2049, .dec 6 2052 2050,
  .inc 1 2051, .jump 2049, .jump 2043, .dec 7 2057 2054, .inc 1 2055, .inc 1 2056]
def mid42 : List Instruction := [
  .jump 2053, .inc 1 2058, .inc 1 2059, .dec 2 2067 2060, .inc 7 2061, .dec 6 2063 2062,
  .jump 2066, .dec 7 2066 2064, .inc 6 2065, .jump 2063, .jump 2059, .dec 7 2070 2068,
  .inc 2 2069, .jump 2067, .dec 1 2074 2071, .inc 7 2072, .inc 6 2073, .jump 2070,
  .dec 6 2080 2075, .inc 7 2076, .dec 6 2079 2077, .inc 1 2078, .jump 2076, .jump 2070,
  .dec 7 2084 2081, .inc 1 2082, .inc 1 2083, .jump 2080, .inc 1 2085, .dec 2 2093 2086,
  .inc 7 2087, .dec 6 2089 2088, .jump 2092, .dec 7 2092 2090, .inc 6 2091, .jump 2089,
  .jump 2085, .dec 7 2096 2094, .inc 2 2095, .jump 2093, .dec 1 2100 2097, .inc 7 2098,
  .inc 6 2099, .jump 2096, .dec 6 2106 2101, .inc 7 2102, .dec 6 2105 2103, .inc 1 2104]
def mid43 : List Instruction := [
  .jump 2102, .jump 2096, .dec 7 2110 2107, .inc 1 2108, .inc 1 2109, .jump 2106,
  .inc 1 2111, .dec 1 2114 2112, .inc 6 2113, .jump 2111, .dec 2 2117 2115, .inc 1 2116,
  .jump 2114, .dec 1 2121 2118, .inc 7 2119, .inc 6 2120, .jump 2117, .dec 6 2127 2122,
  .inc 7 2123, .dec 6 2126 2124, .inc 1 2125, .jump 2123, .jump 2117, .dec 7 2130 2128,
  .inc 2 2129, .jump 2127, .dec 4 2134 2131, .inc 6 2132, .inc 1 2133, .jump 2130,
  .dec 6 2137 2135, .inc 4 2136, .jump 2134, .dec 1 2140 2138, .inc 6 2139, .jump 2137,
  .dec 2 2143 2141, .inc 1 2142, .jump 2140, .dec 1 2147 2144, .inc 7 2145, .inc 6 2146,
  .jump 2143, .dec 6 2153 2148, .inc 7 2149, .dec 6 2152 2150, .inc 1 2151, .jump 2149]
def mid44 : List Instruction := [
  .jump 2143, .dec 7 2156 2154, .inc 2 2155, .jump 2153, .dec 5 2160 2157, .inc 6 2158,
  .inc 1 2159, .jump 2156, .dec 6 2163 2161, .inc 5 2162, .jump 2160, .dec 2 2171 2164,
  .inc 7 2165, .dec 6 2167 2166, .jump 2170, .dec 7 2170 2168, .inc 6 2169, .jump 2167,
  .jump 2163, .dec 7 2174 2172, .inc 2 2173, .jump 2171, .dec 1 2178 2175, .inc 7 2176,
  .inc 6 2177, .jump 2174, .dec 6 2184 2179, .inc 7 2180, .dec 6 2183 2181, .inc 1 2182,
  .jump 2180, .jump 2174, .dec 7 2188 2185, .inc 1 2186, .inc 1 2187, .jump 2184,
  .inc 1 2189, .dec 2 2197 2190, .inc 7 2191, .dec 6 2193 2192, .jump 2196, .dec 7 2196 2194,
  .inc 6 2195, .jump 2193, .jump 2189, .dec 7 2200 2198, .inc 2 2199, .jump 2197]
def mid45 : List Instruction := [
  .dec 1 2204 2201, .inc 7 2202, .inc 6 2203, .jump 2200, .dec 6 2210 2205, .inc 7 2206,
  .dec 6 2209 2207, .inc 1 2208, .jump 2206, .jump 2200, .dec 7 2214 2211, .inc 1 2212,
  .inc 1 2213, .jump 2210, .dec 1 2217 2215, .inc 6 2216, .jump 2214, .dec 2 2220 2218,
  .inc 1 2219, .jump 2217, .dec 1 2224 2221, .inc 7 2222, .inc 6 2223, .jump 2220,
  .dec 6 2230 2225, .inc 7 2226, .dec 6 2229 2227, .inc 1 2228, .jump 2226, .jump 2220,
  .dec 7 2233 2231, .inc 2 2232, .jump 2230, .dec 4 2237 2234, .inc 6 2235, .inc 1 2236,
  .jump 2233, .dec 6 2240 2238, .inc 4 2239, .jump 2237, .dec 1 2243 2241, .inc 6 2242,
  .jump 2240, .dec 2 2246 2244, .inc 1 2245, .jump 2243, .dec 1 2250 2247, .inc 7 2248]
def mid46 : List Instruction := [
  .inc 6 2249, .jump 2246, .dec 6 2256 2251, .inc 7 2252, .dec 6 2255 2253, .inc 1 2254,
  .jump 2252, .jump 2246, .dec 7 2259 2257, .inc 2 2258, .jump 2256, .dec 5 2263 2260,
  .inc 6 2261, .inc 1 2262, .jump 2259, .dec 6 2266 2264, .inc 5 2265, .jump 2263,
  .dec 2 2274 2267, .inc 7 2268, .dec 6 2270 2269, .jump 2273, .dec 7 2273 2271, .inc 6 2272,
  .jump 2270, .jump 2266, .dec 7 2277 2275, .inc 2 2276, .jump 2274, .dec 1 2281 2278,
  .inc 7 2279, .inc 6 2280, .jump 2277, .dec 6 2287 2282, .inc 7 2283, .dec 6 2286 2284,
  .inc 1 2285, .jump 2283, .jump 2277, .dec 7 2291 2288, .inc 1 2289, .inc 1 2290,
  .jump 2287, .inc 1 2292, .dec 1 2295 2293, .inc 6 2294, .jump 2292, .dec 2 2298 2296]
def mid47 : List Instruction := [
  .inc 1 2297, .jump 2295, .dec 1 2302 2299, .inc 7 2300, .inc 6 2301, .jump 2298,
  .dec 6 2308 2303, .inc 7 2304, .dec 6 2307 2305, .inc 1 2306, .jump 2304, .jump 2298,
  .dec 7 2311 2309, .inc 2 2310, .jump 2308, .dec 4 2315 2312, .inc 6 2313, .inc 1 2314,
  .jump 2311, .dec 6 2318 2316, .inc 4 2317, .jump 2315, .dec 1 2321 2319, .inc 6 2320,
  .jump 2318, .dec 2 2324 2322, .inc 1 2323, .jump 2321, .dec 1 2328 2325, .inc 7 2326,
  .inc 6 2327, .jump 2324, .dec 6 2334 2329, .inc 7 2330, .dec 6 2333 2331, .inc 1 2332,
  .jump 2330, .jump 2324, .dec 7 2337 2335, .inc 2 2336, .jump 2334, .dec 3 2341 2338,
  .inc 6 2339, .inc 1 2340, .jump 2337, .dec 6 2344 2342, .inc 3 2343, .jump 2341]
def mid48 : List Instruction := [
  .dec 2 2352 2345, .inc 7 2346, .dec 6 2348 2347, .jump 2351, .dec 7 2351 2349, .inc 6 2350,
  .jump 2348, .jump 2344, .dec 7 2355 2353, .inc 2 2354, .jump 2352, .dec 1 2359 2356,
  .inc 7 2357, .inc 6 2358, .jump 2355, .dec 6 2365 2360, .inc 7 2361, .dec 6 2364 2362,
  .inc 1 2363, .jump 2361, .jump 2355, .dec 7 2369 2366, .inc 1 2367, .inc 1 2368,
  .jump 2365, .inc 1 2370, .dec 1 2373 2371, .inc 6 2372, .jump 2370, .dec 2 2376 2374,
  .inc 1 2375, .jump 2373, .dec 1 2380 2377, .inc 7 2378, .inc 6 2379, .jump 2376,
  .dec 6 2386 2381, .inc 7 2382, .dec 6 2385 2383, .inc 1 2384, .jump 2382, .jump 2376,
  .dec 7 2389 2387, .inc 2 2388, .jump 2386, .dec 3 2393 2390, .inc 6 2391, .inc 1 2392]
def mid49 : List Instruction := [
  .jump 2389, .dec 6 2396 2394, .inc 3 2395, .jump 2393, .dec 1 2399 2397, .inc 6 2398,
  .jump 2396, .dec 2 2402 2400, .inc 1 2401, .jump 2399, .dec 1 2406 2403, .inc 7 2404,
  .inc 6 2405, .jump 2402, .dec 6 2412 2407, .inc 7 2408, .dec 6 2411 2409, .inc 1 2410,
  .jump 2408, .jump 2402, .dec 7 2415 2413, .inc 2 2414, .jump 2412, .dec 5 2419 2416,
  .inc 6 2417, .inc 1 2418, .jump 2415, .dec 6 2422 2420, .inc 5 2421, .jump 2419,
  .dec 2 2430 2423, .inc 7 2424, .dec 6 2426 2425, .jump 2429, .dec 7 2429 2427, .inc 6 2428,
  .jump 2426, .jump 2422, .dec 7 2433 2431, .inc 2 2432, .jump 2430, .dec 1 2437 2434,
  .inc 7 2435, .inc 6 2436, .jump 2433, .dec 6 2443 2438, .inc 7 2439, .dec 6 2442 2440]
def mid50 : List Instruction := [
  .inc 1 2441, .jump 2439, .jump 2433, .dec 7 2447 2444, .inc 1 2445, .inc 1 2446,
  .jump 2443, .inc 1 2448, .dec 2 2456 2449, .inc 7 2450, .dec 6 2452 2451, .jump 2455,
  .dec 7 2455 2453, .inc 6 2454, .jump 2452, .jump 2448, .dec 7 2459 2457, .inc 2 2458,
  .jump 2456, .dec 1 2463 2460, .inc 7 2461, .inc 6 2462, .jump 2459, .dec 6 2469 2464,
  .inc 7 2465, .dec 6 2468 2466, .inc 1 2467, .jump 2465, .jump 2459, .dec 7 2473 2470,
  .inc 1 2471, .inc 1 2472, .jump 2469, .dec 2 2481 2474, .inc 7 2475, .dec 6 2477 2476,
  .jump 2480, .dec 7 2480 2478, .inc 6 2479, .jump 2477, .jump 2473, .dec 7 2484 2482,
  .inc 2 2483, .jump 2481, .dec 1 2488 2485, .inc 7 2486, .inc 6 2487, .jump 2484]
def mid51 : List Instruction := [
  .dec 6 2494 2489, .inc 7 2490, .dec 6 2493 2491, .inc 1 2492, .jump 2490, .jump 2484,
  .dec 7 2498 2495, .inc 1 2496, .inc 1 2497, .jump 2494, .dec 1 2501 2499, .inc 6 2500,
  .jump 2498, .dec 2 2504 2502, .inc 1 2503, .jump 2501, .dec 1 2508 2505, .inc 7 2506,
  .inc 6 2507, .jump 2504, .dec 6 2514 2509, .inc 7 2510, .dec 6 2513 2511, .inc 1 2512,
  .jump 2510, .jump 2504, .dec 7 2517 2515, .inc 2 2516, .jump 2514, .dec 4 2521 2518,
  .inc 6 2519, .inc 1 2520, .jump 2517, .dec 6 2524 2522, .inc 4 2523, .jump 2521,
  .dec 1 2527 2525, .inc 6 2526, .jump 2524, .dec 2 2530 2528, .inc 1 2529, .jump 2527,
  .dec 1 2534 2531, .inc 7 2532, .inc 6 2533, .jump 2530, .dec 6 2540 2535, .inc 7 2536]
def mid52 : List Instruction := [
  .dec 6 2539 2537, .inc 1 2538, .jump 2536, .jump 2530, .dec 7 2543 2541, .inc 2 2542,
  .jump 2540, .dec 5 2547 2544, .inc 6 2545, .inc 1 2546, .jump 2543, .dec 6 2550 2548,
  .inc 5 2549, .jump 2547, .dec 2 2558 2551, .inc 7 2552, .dec 6 2554 2553, .jump 2557,
  .dec 7 2557 2555, .inc 6 2556, .jump 2554, .jump 2550, .dec 7 2561 2559, .inc 2 2560,
  .jump 2558, .dec 1 2565 2562, .inc 7 2563, .inc 6 2564, .jump 2561, .dec 6 2571 2566,
  .inc 7 2567, .dec 6 2570 2568, .inc 1 2569, .jump 2567, .jump 2561, .dec 7 2575 2572,
  .inc 1 2573, .inc 1 2574, .jump 2571, .inc 1 2576, .dec 1 2579 2577, .inc 6 2578,
  .jump 2576, .dec 2 2582 2580, .inc 1 2581, .jump 2579, .dec 1 2586 2583, .inc 7 2584]
def mid53 : List Instruction := [
  .inc 6 2585, .jump 2582, .dec 6 2592 2587, .inc 7 2588, .dec 6 2591 2589, .inc 1 2590,
  .jump 2588, .jump 2582, .dec 7 2595 2593, .inc 2 2594, .jump 2592, .dec 5 2599 2596,
  .inc 6 2597, .inc 1 2598, .jump 2595, .dec 6 2602 2600, .inc 5 2601, .jump 2599,
  .dec 2 2610 2603, .inc 7 2604, .dec 6 2606 2605, .jump 2609, .dec 7 2609 2607, .inc 6 2608,
  .jump 2606, .jump 2602, .dec 7 2613 2611, .inc 2 2612, .jump 2610, .dec 1 2617 2614,
  .inc 7 2615, .inc 6 2616, .jump 2613, .dec 6 2623 2618, .inc 7 2619, .dec 6 2622 2620,
  .inc 1 2621, .jump 2619, .jump 2613, .dec 7 2627 2624, .inc 1 2625, .inc 1 2626,
  .jump 2623, .inc 1 2628, .dec 1 2631 2629, .inc 6 2630, .jump 2628, .dec 2 2634 2632]
def mid54 : List Instruction := [
  .inc 1 2633, .jump 2631, .dec 1 2638 2635, .inc 7 2636, .inc 6 2637, .jump 2634,
  .dec 6 2644 2639, .inc 7 2640, .dec 6 2643 2641, .inc 1 2642, .jump 2640, .jump 2634,
  .dec 7 2647 2645, .inc 2 2646, .jump 2644, .inc 1 2648, .inc 1 2649, .inc 1 2650,
  .dec 2 2658 2651, .inc 7 2652, .dec 6 2654 2653, .jump 2657, .dec 7 2657 2655, .inc 6 2656,
  .jump 2654, .jump 2650, .dec 7 2661 2659, .inc 2 2660, .jump 2658, .dec 1 2665 2662,
  .inc 7 2663, .inc 6 2664, .jump 2661, .dec 6 2671 2666, .inc 7 2667, .dec 6 2670 2668,
  .inc 1 2669, .jump 2667, .jump 2661, .dec 7 2675 2672, .inc 1 2673, .inc 1 2674,
  .jump 2671, .dec 1 2678 2676, .inc 6 2677, .jump 2675, .dec 2 2681 2679, .inc 1 2680]
def mid55 : List Instruction := [
  .jump 2678, .dec 1 2685 2682, .inc 7 2683, .inc 6 2684, .jump 2681, .dec 6 2691 2686,
  .inc 7 2687, .dec 6 2690 2688, .inc 1 2689, .jump 2687, .jump 2681, .dec 7 2694 2692,
  .inc 2 2693, .jump 2691, .inc 1 2695, .inc 1 2696, .inc 1 2697, .dec 1 2700 2698,
  .inc 6 2699, .jump 2697, .dec 2 2703 2701, .inc 1 2702, .jump 2700, .dec 1 2707 2704,
  .inc 7 2705, .inc 6 2706, .jump 2703, .dec 6 2713 2708, .inc 7 2709, .dec 6 2712 2710,
  .inc 1 2711, .jump 2709, .jump 2703, .dec 7 2716 2714, .inc 2 2715, .jump 2713,
  .dec 1 2719 2717, .inc 6 2718, .jump 2716, .dec 2 2722 2720, .inc 1 2721, .jump 2719,
  .dec 1 2726 2723, .inc 7 2724, .inc 6 2725, .jump 2722, .dec 6 2732 2727, .inc 7 2728]
def mid56 : List Instruction := [
  .dec 6 2731 2729, .inc 1 2730, .jump 2728, .jump 2722, .dec 7 2735 2733, .inc 2 2734,
  .jump 2732, .dec 4 2739 2736, .inc 6 2737, .inc 1 2738, .jump 2735, .dec 6 2742 2740,
  .inc 4 2741, .jump 2739, .dec 2 2750 2743, .inc 7 2744, .dec 6 2746 2745, .jump 2749,
  .dec 7 2749 2747, .inc 6 2748, .jump 2746, .jump 2742, .dec 7 2753 2751, .inc 2 2752,
  .jump 2750, .dec 1 2757 2754, .inc 7 2755, .inc 6 2756, .jump 2753, .dec 6 2763 2758,
  .inc 7 2759, .dec 6 2762 2760, .inc 1 2761, .jump 2759, .jump 2753, .dec 7 2767 2764,
  .inc 1 2765, .inc 1 2766, .jump 2763, .inc 1 2768, .dec 1 2771 2769, .inc 6 2770,
  .jump 2768, .dec 2 2774 2772, .inc 1 2773, .jump 2771, .dec 1 2778 2775, .inc 7 2776]
def mid57 : List Instruction := [
  .inc 6 2777, .jump 2774, .dec 6 2784 2779, .inc 7 2780, .dec 6 2783 2781, .inc 1 2782,
  .jump 2780, .jump 2774, .dec 7 2787 2785, .inc 2 2786, .jump 2784, .dec 5 2791 2788,
  .inc 6 2789, .inc 1 2790, .jump 2787, .dec 6 2794 2792, .inc 5 2793, .jump 2791,
  .dec 2 2802 2795, .inc 7 2796, .dec 6 2798 2797, .jump 2801, .dec 7 2801 2799, .inc 6 2800,
  .jump 2798, .jump 2794, .dec 7 2805 2803, .inc 2 2804, .jump 2802, .dec 1 2809 2806,
  .inc 7 2807, .inc 6 2808, .jump 2805, .dec 6 2815 2810, .inc 7 2811, .dec 6 2814 2812,
  .inc 1 2813, .jump 2811, .jump 2805, .dec 7 2819 2816, .inc 1 2817, .inc 1 2818,
  .jump 2815, .inc 1 2820, .dec 2 2828 2821, .inc 7 2822, .dec 6 2824 2823, .jump 2827]
def mid58 : List Instruction := [
  .dec 7 2827 2825, .inc 6 2826, .jump 2824, .jump 2820, .dec 7 2831 2829, .inc 2 2830,
  .jump 2828, .dec 1 2835 2832, .inc 7 2833, .inc 6 2834, .jump 2831, .dec 6 2841 2836,
  .inc 7 2837, .dec 6 2840 2838, .inc 1 2839, .jump 2837, .jump 2831, .dec 7 2845 2842,
  .inc 1 2843, .inc 1 2844, .jump 2841, .inc 1 2846, .dec 2 2854 2847, .inc 7 2848,
  .dec 6 2850 2849, .jump 2853, .dec 7 2853 2851, .inc 6 2852, .jump 2850, .jump 2846,
  .dec 7 2857 2855, .inc 2 2856, .jump 2854, .dec 1 2861 2858, .inc 7 2859, .inc 6 2860,
  .jump 2857, .dec 6 2867 2862, .inc 7 2863, .dec 6 2866 2864, .inc 1 2865, .jump 2863,
  .jump 2857, .dec 7 2871 2868, .inc 1 2869, .inc 1 2870, .jump 2867, .dec 1 2874 2872]
def mid59 : List Instruction := [
  .inc 6 2873, .jump 2871, .dec 2 2877 2875, .inc 1 2876, .jump 2874, .dec 1 2881 2878,
  .inc 7 2879, .inc 6 2880, .jump 2877, .dec 6 2887 2882, .inc 7 2883, .dec 6 2886 2884,
  .inc 1 2885, .jump 2883, .jump 2877, .dec 7 2890 2888, .inc 2 2889, .jump 2887,
  .inc 1 2891, .inc 1 2892, .inc 1 2893, .dec 1 2896 2894, .inc 6 2895, .jump 2893,
  .dec 2 2899 2897, .inc 1 2898, .jump 2896, .dec 1 2903 2900, .inc 7 2901, .inc 6 2902,
  .jump 2899, .dec 6 2909 2904, .inc 7 2905, .dec 6 2908 2906, .inc 1 2907, .jump 2905,
  .jump 2899, .dec 7 2912 2910, .inc 2 2911, .jump 2909, .inc 1 2913, .inc 1 2914,
  .inc 1 2915, .dec 1 2918 2916, .inc 6 2917, .jump 2915, .dec 2 2921 2919, .inc 1 2920]
def mid60 : List Instruction := [
  .jump 2918, .dec 1 2925 2922, .inc 7 2923, .inc 6 2924, .jump 2921, .dec 6 2931 2926,
  .inc 7 2927, .dec 6 2930 2928, .inc 1 2929, .jump 2927, .jump 2921, .dec 7 2934 2932,
  .inc 2 2933, .jump 2931, .dec 4 2938 2935, .inc 6 2936, .inc 1 2937, .jump 2934,
  .dec 6 2941 2939, .inc 4 2940, .jump 2938, .dec 2 2949 2942, .inc 7 2943, .dec 6 2945 2944,
  .jump 2948, .dec 7 2948 2946, .inc 6 2947, .jump 2945, .jump 2941, .dec 7 2952 2950,
  .inc 2 2951, .jump 2949, .dec 1 2956 2953, .inc 7 2954, .inc 6 2955, .jump 2952,
  .dec 6 2962 2957, .inc 7 2958, .dec 6 2961 2959, .inc 1 2960, .jump 2958, .jump 2952,
  .dec 7 2966 2963, .inc 1 2964, .inc 1 2965, .jump 2962, .inc 1 2967, .dec 2 2975 2968]
def mid61 : List Instruction := [
  .inc 7 2969, .dec 6 2971 2970, .jump 2974, .dec 7 2974 2972, .inc 6 2973, .jump 2971,
  .jump 2967, .dec 7 2978 2976, .inc 2 2977, .jump 2975, .dec 1 2982 2979, .inc 7 2980,
  .inc 6 2981, .jump 2978, .dec 6 2988 2983, .inc 7 2984, .dec 6 2987 2985, .inc 1 2986,
  .jump 2984, .jump 2978, .dec 7 2992 2989, .inc 1 2990, .inc 1 2991, .jump 2988,
  .inc 1 2993, .dec 1 2996 2994, .inc 6 2995, .jump 2993, .dec 2 2999 2997, .inc 1 2998,
  .jump 2996, .dec 1 3003 3000, .inc 7 3001, .inc 6 3002, .jump 2999, .dec 6 3009 3004,
  .inc 7 3005, .dec 6 3008 3006, .inc 1 3007, .jump 3005, .jump 2999, .dec 7 3012 3010,
  .inc 2 3011, .jump 3009, .dec 2 3020 3013, .inc 7 3014, .dec 6 3016 3015, .jump 3019]
def mid62 : List Instruction := [
  .dec 7 3019 3017, .inc 6 3018, .jump 3016, .jump 3012, .dec 7 3023 3021, .inc 2 3022,
  .jump 3020, .dec 1 3027 3024, .inc 7 3025, .inc 6 3026, .jump 3023, .dec 6 3033 3028,
  .inc 7 3029, .dec 6 3032 3030, .inc 1 3031, .jump 3029, .jump 3023, .dec 7 3037 3034,
  .inc 1 3035, .inc 1 3036, .jump 3033, .inc 1 3038, .dec 1 3041 3039, .inc 6 3040,
  .jump 3038, .dec 2 3044 3042, .inc 1 3043, .jump 3041, .dec 1 3048 3045, .inc 7 3046,
  .inc 6 3047, .jump 3044, .dec 6 3054 3049, .inc 7 3050, .dec 6 3053 3051, .inc 1 3052,
  .jump 3050, .jump 3044, .dec 7 3057 3055, .inc 2 3056, .jump 3054, .inc 1 3058,
  .inc 1 3059, .inc 1 3060, .dec 1 3063 3061, .inc 6 3062, .jump 3060, .dec 2 3066 3064]
def mid63 : List Instruction := [
  .inc 1 3065, .jump 3063, .dec 1 3070 3067, .inc 7 3068, .inc 6 3069, .jump 3066,
  .dec 6 3076 3071, .inc 7 3072, .dec 6 3075 3073, .inc 1 3074, .jump 3072, .jump 3066,
  .dec 7 3079 3077, .inc 2 3078, .jump 3076, .dec 4 3083 3080, .inc 6 3081, .inc 1 3082,
  .jump 3079, .dec 6 3086 3084, .inc 4 3085, .jump 3083, .dec 2 3094 3087, .inc 7 3088,
  .dec 6 3090 3089, .jump 3093, .dec 7 3093 3091, .inc 6 3092, .jump 3090, .jump 3086,
  .dec 7 3097 3095, .inc 2 3096, .jump 3094, .dec 1 3101 3098, .inc 7 3099, .inc 6 3100,
  .jump 3097, .dec 6 3107 3102, .inc 7 3103, .dec 6 3106 3104, .inc 1 3105, .jump 3103,
  .jump 3097, .dec 7 3111 3108, .inc 1 3109, .inc 1 3110, .jump 3107, .inc 1 3112]
def mid64 : List Instruction := [
  .dec 2 3120 3113, .inc 7 3114, .dec 6 3116 3115, .jump 3119, .dec 7 3119 3117, .inc 6 3118,
  .jump 3116, .jump 3112, .dec 7 3123 3121, .inc 2 3122, .jump 3120, .dec 1 3127 3124,
  .inc 7 3125, .inc 6 3126, .jump 3123, .dec 6 3133 3128, .inc 7 3129, .dec 6 3132 3130,
  .inc 1 3131, .jump 3129, .jump 3123, .dec 7 3137 3134, .inc 1 3135, .inc 1 3136,
  .jump 3133, .inc 1 3138, .dec 1 3141 3139, .inc 6 3140, .jump 3138, .dec 2 3144 3142,
  .inc 1 3143, .jump 3141, .dec 1 3148 3145, .inc 7 3146, .inc 6 3147, .jump 3144,
  .dec 6 3154 3149, .inc 7 3150, .dec 6 3153 3151, .inc 1 3152, .jump 3150, .jump 3144,
  .dec 7 3157 3155, .inc 2 3156, .jump 3154, .dec 5 3161 3158, .inc 6 3159, .inc 1 3160]
def mid65 : List Instruction := [
  .jump 3157, .dec 6 3164 3162, .inc 5 3163, .jump 3161, .dec 1 3167 3165, .inc 6 3166,
  .jump 3164, .dec 2 3170 3168, .inc 1 3169, .jump 3167, .dec 1 3174 3171, .inc 7 3172,
  .inc 6 3173, .jump 3170, .dec 6 3180 3175, .inc 7 3176, .dec 6 3179 3177, .inc 1 3178,
  .jump 3176, .jump 3170, .dec 7 3183 3181, .inc 2 3182, .jump 3180, .dec 5 3187 3184,
  .inc 6 3185, .inc 1 3186, .jump 3183, .dec 6 3190 3188, .inc 5 3189, .jump 3187,
  .dec 2 3198 3191, .inc 7 3192, .dec 6 3194 3193, .jump 3197, .dec 7 3197 3195, .inc 6 3196,
  .jump 3194, .jump 3190, .dec 7 3201 3199, .inc 2 3200, .jump 3198, .dec 1 3205 3202,
  .inc 7 3203, .inc 6 3204, .jump 3201, .dec 6 3211 3206, .inc 7 3207, .dec 6 3210 3208]
def mid66 : List Instruction := [
  .inc 1 3209, .jump 3207, .jump 3201, .dec 7 3215 3212, .inc 1 3213, .inc 1 3214,
  .jump 3211, .inc 1 3216, .inc 1 3217, .dec 1 3220 3218, .inc 6 3219, .jump 3217,
  .dec 2 3223 3221, .inc 1 3222, .jump 3220, .dec 1 3227 3224, .inc 7 3225, .inc 6 3226,
  .jump 3223, .dec 6 3233 3228, .inc 7 3229, .dec 6 3232 3230, .inc 1 3231, .jump 3229,
  .jump 3223, .dec 7 3236 3234, .inc 2 3235, .jump 3233, .dec 4 3240 3237, .inc 6 3238,
  .inc 1 3239, .jump 3236, .dec 6 3243 3241, .inc 4 3242, .jump 3240, .dec 2 3251 3244,
  .inc 7 3245, .dec 6 3247 3246, .jump 3250, .dec 7 3250 3248, .inc 6 3249, .jump 3247,
  .jump 3243, .dec 7 3254 3252, .inc 2 3253, .jump 3251, .dec 1 3258 3255, .inc 7 3256]
def mid67 : List Instruction := [
  .inc 6 3257, .jump 3254, .dec 6 3264 3259, .inc 7 3260, .dec 6 3263 3261, .inc 1 3262,
  .jump 3260, .jump 3254, .dec 7 3268 3265, .inc 1 3266, .inc 1 3267, .jump 3264,
  .inc 1 3269, .dec 1 3272 3270, .inc 6 3271, .jump 3269, .dec 2 3275 3273, .inc 1 3274,
  .jump 3272, .dec 1 3279 3276, .inc 7 3277, .inc 6 3278, .jump 3275, .dec 6 3285 3280,
  .inc 7 3281, .dec 6 3284 3282, .inc 1 3283, .jump 3281, .jump 3275, .dec 7 3288 3286,
  .inc 2 3287, .jump 3285, .dec 5 3292 3289, .inc 6 3290, .inc 1 3291, .jump 3288,
  .dec 6 3295 3293, .inc 5 3294, .jump 3292, .dec 2 3303 3296, .inc 7 3297, .dec 6 3299 3298,
  .jump 3302, .dec 7 3302 3300, .inc 6 3301, .jump 3299, .jump 3295, .dec 7 3306 3304]
def mid68 : List Instruction := [
  .inc 2 3305, .jump 3303, .dec 1 3310 3307, .inc 7 3308, .inc 6 3309, .jump 3306,
  .dec 6 3316 3311, .inc 7 3312, .dec 6 3315 3313, .inc 1 3314, .jump 3312, .jump 3306,
  .dec 7 3320 3317, .inc 1 3318, .inc 1 3319, .jump 3316, .inc 1 3321]
def mid : List Instruction := [mid0, mid1, mid2, mid3, mid4, mid5, mid6, mid7, mid8, mid9, mid10, mid11, mid12, mid13, mid14, mid15, mid16, mid17, mid18, mid19, mid20, mid21, mid22, mid23, mid24, mid25, mid26, mid27, mid28, mid29, mid30, mid31, mid32, mid33, mid34, mid35, mid36, mid37, mid38, mid39, mid40, mid41, mid42, mid43, mid44, mid45, mid46, mid47, mid48, mid49, mid50, mid51, mid52, mid53, mid54, mid55, mid56, mid57, mid58, mid59, mid60, mid61, mid62, mid63, mid64, mid65, mid66, mid67, mid68].flatten
def post0 : List Instruction := [
  .jump 39, .dec 1 3325 3323, .inc 6 3324, .jump 3322, .dec 2 3328 3326, .inc 1 3327,
  .jump 3325, .dec 1 3332 3329, .inc 7 3330, .inc 6 3331, .jump 3328, .dec 6 3338 3333,
  .inc 7 3334, .dec 6 3337 3335, .inc 1 3336, .jump 3334, .jump 3328, .dec 7 3341 3339,
  .inc 2 3340, .jump 3338, .dec 4 3345 3342, .inc 6 3343, .inc 1 3344, .jump 3341,
  .dec 6 3348 3346, .inc 4 3347, .jump 3345, .dec 2 3356 3349, .inc 7 3350, .dec 6 3352 3351,
  .jump 3355, .dec 7 3355 3353, .inc 6 3354, .jump 3352, .jump 3348, .dec 7 3359 3357,
  .inc 2 3358, .jump 3356, .dec 1 3363 3360, .inc 7 3361, .inc 6 3362, .jump 3359,
  .dec 6 3369 3364, .inc 7 3365, .dec 6 3368 3366, .inc 1 3367, .jump 3365, .jump 3359]
def post1 : List Instruction := [
  .dec 7 3373 3370, .inc 1 3371, .inc 1 3372, .jump 3369, .dec 1 3376 3374, .inc 6 3375,
  .jump 3373, .dec 6 3383 3377, .dec 5 3379 3378, .jump 3376, .inc 5 3380, .dec 6 3383 3381,
  .inc 5 3382, .jump 3380, .dec 5 3385 3384, .jump 3392, .dec 4 3389 3386, .inc 6 3387,
  .inc 1 3388, .jump 3385, .dec 6 3392 3390, .inc 4 3391, .jump 3389, .dec 4 3394 3393,
  .jump 3392, .dec 5 3396 3395, .jump 3394, .dec 4 3423 3397, .dec 1 3400 3398, .inc 6 3399,
  .jump 3397, .dec 2 3403 3401, .inc 1 3402, .jump 3400, .dec 1 3407 3404, .inc 7 3405,
  .inc 6 3406, .jump 3403, .dec 6 3413 3408, .inc 7 3409, .dec 6 3412 3410, .inc 1 3411,
  .jump 3409, .jump 3403, .dec 7 3416 3414, .inc 2 3415, .jump 3413, .dec 5 3420 3417]
def post2 : List Instruction := [
  .inc 6 3418, .inc 1 3419, .jump 3416, .dec 6 3423 3421, .inc 5 3422, .jump 3420,
  .dec 5 3427 3424, .dec 5 3427 3425, .dec 5 3427 3426, .decHalt 5 3427, .dec 5 3429 3428, .jump 3427,
  .dec 2 3437 3430, .inc 7 3431, .dec 6 3433 3432, .jump 3436, .dec 7 3436 3434, .inc 6 3435,
  .jump 3433, .jump 3429, .dec 7 3440 3438, .inc 2 3439, .jump 3437, .dec 6 0 3441,
  .inc 5 3442, .jump 3440]
def post : List Instruction := [post0, post1, post2].flatten
def program (pc : Nat) : Instruction :=
  if pc < 40 then pre.getD pc .halt else if pc < 3321 then mid.getD (pc-40) .halt else post.getD (pc-3321) (.jump pc)

theorem mid_eq_compile : mid = compile C195.batchCode 40 3321 [] [] := by rfl

theorem mid_length : mid.length = 3281 := by decide

theorem batch_embedded : Embedded program C195.batchCode 40 3321 [] [] := by
  intro i hi
  have eqsize : C195.batchCode.size = 3281 := by rw [← compile_length C195.batchCode 40 3321 [] [], ← mid_eq_compile, mid_length]
  have ha : ¬ 40+i < 40 := by omega
  have hb : 40+i < 3321 := by omega
  simp only [program,if_neg ha,if_pos hb,Nat.add_sub_cancel_left]
  rw [mid_eq_compile, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa only [compile_length] using hi)]
  rfl

theorem selected_batch (n t stack c u v y delta tail : Nat) :
    Reaches program ⟨40,Frame.regs ⟨n,t,stack,c,u,v,pair y (pair delta tail)⟩⟩
      (some ⟨3321,(save ⟨n,t,stack,c,u+delta,v+y,tail⟩ (C195.rowList (u+delta) (v+y) c u)).regs⟩) :=
  (C195.batch_eval n t stack c u v y delta tail).compiled program 40 3321 [] [] batch_embedded

end C195.Literal
#print axioms C195.Literal.selected_batch
